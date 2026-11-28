import CyclotomicNodes

noncomputable section
open Finset Polynomial New New.Selmer Hearthline.ShellIndices Hearthline.CyclotomicNodes
open Hearthline.SampleInterpolation
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.ShellSampling

variable {p : ℕ} [ThePrime p]

def mass (p n k : ℕ) : ℝ≥0 := k * (rootRadius p (n+1) : ℝ≥0)
def excess (p n m : ℕ) : ℝ≥0 := mass p n (charge p n m)

theorem coe_mass (p n k : ℕ) : (mass p n k : ℝ≥0∞) = (k : ℝ≥0∞)*radius p n := by
  simp only [mass,ENNReal.coe_mul,ENNReal.coe_natCast,radius]

theorem coe_excess (p n m : ℕ) : (excess p n m : ℝ≥0∞) = (charge p n m : ℝ≥0∞)*radius p n :=
  coe_mass p n _

def sameCount (g : (intQpBar p)[X]) (n : ℕ) := (rootsOfValuation g (rootRadius p (n+1))).card

private def factor (s : Multiset (intQpBar p)) := (s.map fun a ↦ (X-C a : (intQpBar p)[X])).prod

private theorem monic_degree (s : Multiset (intQpBar p)) : (factor s).Monic ∧ (factor s).natDegree=s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [factor]
  | cons a s ih =>
    simp only [factor,Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons]
    exact ⟨(monic_X_sub_C a).mul ih.1,by
      change ((X-C a)*factor s).natDegree = s.card+1
      rw [natDegree_mul (monic_X_sub_C a).ne_zero ih.1.ne_zero,natDegree_X_sub_C,ih.2,add_comm]⟩

private theorem factor_read (s : Multiset (intQpBar p)) (y : intQpBar p) :
    ellVal ((factor s).eval y).val = (s.map fun a ↦ ellVal (y-a).val).sum := by
  simp only [factor,eval_multiset_prod,Multiset.map_map,Function.comp_def,eval_sub,eval_X,eval_C,
    ellVal_multiset_prod]

/-- A predetermined prefix of m+1 primitive points contains a witness for every
integral polynomial with m roots on this shell, counted with multiplicity. The
polynomial may have arbitrarily many roots elsewhere. -/
theorem sample_prefix {n : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (g : (intQpBar p)[X]) (room : sameCount g n < width p n) :
    ∃ j ≤ sameCount g n, ellVal (g.eval (node ω j)).val ≤
      gaussVal (rootRadius p (n+1)) g + excess p n (sameCount g n) := by
  let R := rootsOfValuation g (rootRadius p (n+1))
  let m := R.card
  have hp : p.Prime := Fact.out
  have fits (i : ℕ) (hi : i ∈ range (m+1)) : i < width p n :=
    (Nat.le_of_lt_succ (mem_range.1 hi)).trans_lt room
  have inj : Set.InjOn (node ω) (range (m+1)) := fun _ hi _ hj ↦
    node_injOn prim (mem_range.2 (fits _ hi)) (mem_range.2 (fits _ hj))
  obtain ⟨j,hj,sample⟩ := one_integral_node (node ω) inj (factor R) (monic_degree R).1 (monic_degree R).2
  have jle : j ≤ m := Nat.le_of_lt_succ (mem_range.1 hj)
  refine ⟨j,jle,?_⟩
  rw [product_val prim (fits j hj) _ (fun i hi ↦ fits i (mem_erase.1 hi).2) (notMem_erase j _)] at sample
  have capped : ellVal ((factor R).eval (node ω j)).val ≤ ((m+charge p n m : ℕ) : ℝ≥0∞)*radius p n :=
    sample.trans (mul_le_mul_left (Nat.cast_le.2 (upper_erase hp.one_lt n m j jle)) _)
  let b : ℝ≥0∞ := (m : ℝ≥0∞)*radius p n
  have finite : b ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  apply (ENNReal.add_le_add_iff_right finite).1
  change ellVal (g.eval (node ω j)).val+b ≤ (gaussVal _ g+excess p n m)+b
  calc _ = gaussVal (rootRadius p (n+1)) g + ellVal ((factor R).eval (node ω j)).val := by
          rw [factor_read]
          exact ellVal_eval_add_card_mul g (node_val prim j)
    _ ≤ gaussVal _ g + ((m+charge p n m : ℕ) : ℝ≥0∞)*radius p n := add_le_add_right capped _
    _ = _ := by rw [Nat.cast_add,add_mul,coe_excess]; dsimp [b]; ac_rfl

def extremal (ω : intQpBar p) (m : ℕ) : (intQpBar p)[X] :=
  ∏ i ∈ range m, (X-C (node ω i))

theorem extremal_gauss {n : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (m : ℕ) (r : ℚ≥0) :
    gaussVal r (extremal ω m) = (m:ℝ≥0∞)*min (radius p n) (r : ℝ≥0) := by
  simp [extremal,gaussVal_prod,gaussVal_X_sub_C,node_val prim,nsmul_eq_mul]

theorem extremal_hits (ω : intQpBar p) {j m : ℕ} (hit : j < m) :
    (extremal ω m).eval (node ω j) = 0 := by
  simp only [extremal,eval_prod,eval_sub,eval_X,eval_C]
  exact prod_eq_zero (mem_range.2 hit) (sub_self _)

theorem extremal_free {n j m : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (hj : j < width p n) (free : m ≤ j) :
    ellVal ((extremal ω m).eval (node ω j)).val = ((∑ i ∈ range m, pair p n i j : ℕ) : ℝ≥0∞)*radius p n := by
  simp only [extremal,eval_prod,eval_sub,eval_X,eval_C]
  exact product_val prim hj _ (fun _ hi ↦ (mem_range.1 hi).trans_le (free.trans hj.le)) (by simpa using free)

/-- This one explicit product forces at least the stated excess at *every* primitive
point of the shell. -/
theorem extremal_lower {n : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (m : ℕ) {ζ : intQpBar p} (hζ : IsPrimitiveRoot ζ (p^(n+1))) :
    gaussVal (rootRadius p (n+1)) (extremal ω m) + excess p n m ≤ ellVal ((extremal ω m).eval (ζ-1)).val := by
  have hp : p.Prime := Fact.out
  obtain ⟨j,hj,rfl⟩ := mem_image.1 ((all_nodes prim).symm ▸ (mem_primitiveRoots (pow_pos hp.pos _)).2 hζ)
  change _ ≤ ellVal ((extremal ω m).eval (node ω j)).val
  by_cases hit : j < m
  · rw [extremal_hits ω hit]; simp [ellVal_zero]
  · rw [extremal_free prim (mem_range.1 hj) (Nat.le_of_not_gt hit),extremal_gauss prim,
      show min (radius p n) ((rootRadius p (n+1) : ℝ≥0):ℝ≥0∞)=radius p n from min_self _,coe_excess,← add_mul,← Nat.cast_add]
    exact mul_le_mul_left (Nat.cast_le.2 (lower_prefix hp.one_lt n m j)) _

/-- At the first unused point the lower bound is attained. -/
theorem extremal_next {n m : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (free : m < width p n) :
    ellVal ((extremal ω m).eval (node ω m)).val =
      gaussVal (rootRadius p (n+1)) (extremal ω m) + excess p n m := by
  apply le_antisymm _ (extremal_lower prim m (primitive_exp prim m))
  change ellVal ((extremal ω m).eval (node ω m)).val ≤ _
  rw [extremal_free prim free le_rfl,extremal_gauss prim,
    show min (radius p n) ((rootRadius p (n+1) : ℝ≥0):ℝ≥0∞)=radius p n from min_self _,coe_excess,← add_mul,← Nat.cast_add]
  apply mul_le_mul_left (Nat.cast_le.2 _) _
  have er : (range (m+1)).erase m = range m := by
    ext i
    simp only [mem_erase,mem_range]
    omega
  simpa only [er] using upper_erase (Fact.out : p.Prime).one_lt n m m le_rfl

theorem all_hit {n : ℕ} {ω ζ : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (hζ : IsPrimitiveRoot ζ (p^(n+1))) :
    (extremal ω (width p n)).eval (ζ-1) = 0 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.1 ((all_nodes prim).symm ▸
    (mem_primitiveRoots (pow_pos (Fact.out : p.Prime).pos _)).2 hζ)
  exact extremal_hits ω (mem_range.1 hj)

end Hearthline.ShellSampling
