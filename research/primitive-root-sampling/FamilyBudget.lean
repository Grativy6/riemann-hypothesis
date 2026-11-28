import ShellSampling

noncomputable section
open Finset Polynomial New New.Selmer Hearthline.ShellIndices Hearthline.CyclotomicNodes
open Hearthline.ShellSampling
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.FamilyBudget

def good (p n m : ℕ) (δ : ℝ≥0) : Prop := m < width p n ∧ excess p n m ≤ δ

private theorem some_failure (p n : ℕ) (δ : ℝ≥0) : ∃ m, ¬good p n m δ :=
  ⟨width p n,fun h ↦ (lt_irrefl _) h.1⟩

def firstFailure (p n : ℕ) (δ : ℝ≥0) : ℕ := Nat.find (some_failure p n δ)
def threshold (p : ℕ) (K : Finset ℕ) (δ : ℝ≥0) := ∑ n ∈ K, mass p n (firstFailure p n δ)

theorem failure_bad (p n : ℕ) (δ : ℝ≥0) : ¬ good p n (firstFailure p n δ) δ :=
  Nat.find_spec (some_failure ..)

theorem failure_le {p n m : ℕ} {δ : ℝ≥0} (bad : ¬good p n m δ) : firstFailure p n δ ≤ m :=
  Nat.find_min' (some_failure ..) bad

theorem failure_le_width (p n : ℕ) (δ : ℝ≥0) : firstFailure p n δ ≤ width p n :=
  failure_le (fun h ↦ (lt_irrefl _) h.1)

variable {p : ℕ} [ThePrime p]

/-- The total mass of roots on the specified admissible shells, including multiplicity. -/
theorem mass_le_gauss {ρ : ℚ≥0} (K : Finset ℕ)
    (allowed : ∀ n ∈ K, rootRadius p (n+1) ≤ ρ) (g : (intQpBar p)[X]) :
    (∑ n ∈ K, mass p n (sameCount g n) : ℝ≥0) ≤ gaussVal ρ g := by
  let H := K.sup id+1
  have cover : K.image Nat.succ ⊆ radiusExponents p ρ H := by
    intro h hh
    obtain ⟨n,hn,rfl⟩ := mem_image.1 hh
    exact mem_radiusExponents.2 ⟨by omega,Nat.succ_le_succ (Finset.le_sup (f := id) hn),allowed n hn⟩
  let term (h : ℕ) := ((rootsOfValuation g (rootRadius p h)).card : ℝ≥0∞)*
    ((rootRadius p h : ℝ≥0) : ℝ≥0∞)
  calc _ = ∑ h ∈ K.image Nat.succ, term h := by
          rw [sum_image (fun i _ j _ eq ↦ Nat.succ.inj eq)]
          simp only [ENNReal.ofNNReal_finsetSum,coe_mass,term,sameCount,radius]
    _ ≤ ∑ h ∈ radiusExponents p ρ H, term h := sum_le_sum_of_subset cover
    _ ≤ _ := sum_card_rootsOfValuation_mul_le g

/-- Below the total blocking cost a single shell has enough uncontaminated nodes.
The points used at that shell are fixed once its root count is known. -/
theorem select_poly {ρ : ℚ≥0} (K : Finset ℕ) (allowed : ∀ n ∈ K, rootRadius p (n+1) ≤ ρ)
    {B δ : ℝ≥0} (below : B < threshold p K δ) (g : (intQpBar p)[X]) (hg : gaussVal ρ g ≤ B) :
    ∃ n ∈ K, ∃ ζ : intQpBar p, IsPrimitiveRoot ζ (p^(n+1)) ∧
      ellVal (g.eval (ζ-1)).val ≤ gaussVal (rootRadius p (n+1)) g + δ := by
  have choose_n : ∃ n ∈ K, good p n (sameCount g n) δ := by
    by_contra! all
    have total : threshold p K δ ≤ ∑ n ∈ K, mass p n (sameCount g n) :=
      sum_le_sum fun n hn ↦ mul_le_mul_left (Nat.cast_le.2 (failure_le (all n hn))) _
    exact below.not_ge (total.trans (ENNReal.coe_le_coe.1 ((mass_le_gauss K allowed g).trans hg)))
  obtain ⟨n,hn,room,small⟩ := choose_n
  obtain ⟨ω,prim⟩ := exists_isPrimitiveRoot_pow (ℓ := p) (n+1)
  obtain ⟨j,_,estimate⟩ := sample_prefix prim g room
  exact ⟨n,hn,_,primitive_exp prim j,estimate.trans (add_le_add_right (ENNReal.coe_le_coe.2 small) _)⟩

theorem extremal_origin {n : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1))) (m : ℕ) :
    ellVal ((extremal ω m).eval 0).val = mass p n m := by
  simp only [extremal,eval_prod,eval_sub,eval_X,eval_C,zero_sub,ellVal_prod,ellVal_neg,node_val prim,
    sum_const,card_range,nsmul_eq_mul,coe_mass]

/-- The blocking polynomial on a shell already fails when the comparison point
is zero. Its initial reading is exactly the mass charged for that shell. -/
theorem block_shell {n : ℕ} {ω ζ : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (δ : ℝ≥0) (hζ : IsPrimitiveRoot ζ (p^(n+1))) :
    ellVal ((extremal ω (firstFailure p n δ)).eval 0).val + δ <
      ellVal ((extremal ω (firstFailure p n δ)).eval (ζ-1)).val := by
  let m := firstFailure p n δ
  change ellVal ((extremal ω m).eval 0).val + δ < _
  rw [extremal_origin prim]
  by_cases full : m = width p n
  · change (mass p n m : ℝ≥0∞)+δ < ellVal ((extremal ω m).eval (ζ-1)).val
    rw [full,all_hit prim hζ]
    simp [ellVal_zero]
  · have close : m < width p n := lt_of_le_of_ne (failure_le_width ..) full
    have cost : δ < excess p n m := lt_of_not_ge (fun e ↦ failure_bad p n δ ⟨close,e⟩)
    have lower := extremal_lower prim m hζ
    rw [extremal_gauss prim,show min (radius p n) ((rootRadius p (n+1):ℝ≥0):ℝ≥0∞)=radius p n from min_self _,
      ← coe_mass] at lower
    exact ((ENNReal.add_lt_add_iff_left ENNReal.coe_ne_top).2 (ENNReal.coe_lt_coe.2 cost)).trans_le lower

/-- A common point handles every polynomial and the total. This is the interface
needed to move one coordinate in the maintained argument. -/
theorem select_family {ρ : ℚ≥0} (K : Finset ℕ) (allowed : ∀ n ∈ K, rootRadius p (n+1) ≤ ρ)
    {B δ : ℝ≥0} (below : B < threshold p K δ) {ι : Type} [Fintype ι]
    (g : ι → (intQpBar p)[X]) (x : ι → intQpBar p)
    (deep : ∀ i, (ρ : ℝ≥0) ≤ ellVal (x i).val)
    (initial : ∑ i, ellVal ((g i).eval (x i)).val ≤ B) :
    ∃ n ∈ K, ∃ ζ : intQpBar p, IsPrimitiveRoot ζ (p^(n+1)) ∧
      (∀ i, ellVal ((g i).eval (ζ-1)).val ≤ ellVal ((g i).eval (x i)).val + δ) ∧
      ∑ i, ellVal ((g i).eval (ζ-1)).val ≤ (∑ i, ellVal ((g i).eval (x i)).val) + δ := by
  have old (i : ι) := gaussVal_le_eval (g i) (deep i)
  have total : gaussVal ρ (∏ i,g i) ≤ B := by
    rw [gaussVal_prod]
    exact (sum_le_sum fun i _ ↦ old i).trans initial
  obtain ⟨n,hn,ζ,prim,sampled⟩ := select_poly K allowed below _ total
  have dist : ellVal (ζ-1).val = radius p n := ellVal_sub_one_eq_rootRadius (by omega) prim
  have each (i : ι) := (gaussVal_mono (allowed n hn) (g i)).trans (old i)
  have all := sum_le_sum (s := univ) fun i _ ↦ each i
  rw [eval_prod,ellVal_prod,gaussVal_prod] at sampled
  refine ⟨n,hn,ζ,prim,fun i ↦ ?_,sampled.trans (add_le_add_left all _)⟩
  exact (le_add_of_sum_le_sum_add (fun i ↦ gaussVal_le_eval (g i) dist.ge)
    (ne_top_of_le_ne_top ENNReal.coe_ne_top (all.trans initial)) sampled i).trans (add_le_add_left (each i) _)

def covers (p : ℕ) [ThePrime p] (ρ : ℚ≥0) (K : Finset ℕ) (B δ : ℝ≥0) : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ι → (intQpBar p)[X]) (x : ι → intQpBar p),
    (∀ i, (ρ : ℝ≥0) ≤ ellVal (x i).val) → (∑ i, ellVal ((g i).eval (x i)).val ≤ B) →
      ∃ n ∈ K, ∃ ζ : intQpBar p, IsPrimitiveRoot ζ (p^(n+1)) ∧
        ∀ i, ellVal ((g i).eval (ζ-1)).val ≤ ellVal ((g i).eval (x i)).val + δ

/-- The exact threshold for the simultaneous one-variable problem. Necessity uses
one polynomial per candidate order. All the starting points can be zero. -/
theorem covers_iff {ρ : ℚ≥0} (K : Finset ℕ) (allowed : ∀ n ∈ K, rootRadius p (n+1) ≤ ρ)
    (B δ : ℝ≥0) : covers p ρ K B δ ↔ B < threshold p K δ := by
  constructor
  · intro works
    by_contra! enough
    choose ω pr using fun n : ℕ ↦ exists_isPrimitiveRoot_pow (ℓ := p) (n+1)
    let g (i : K) := extremal (ω i.val) (firstFailure p i.val δ)
    have init : ∑ i : K, ellVal ((g i).eval 0).val ≤ B := by
      simp only [g,extremal_origin (pr _)]
      rw [Finset.sum_coe_sort K (fun n ↦ (mass p n (firstFailure p n δ) : ℝ≥0∞)),← ENNReal.ofNNReal_finsetSum]
      exact ENNReal.coe_le_coe.2 enough
    obtain ⟨n,hn,ζ,hζ,each⟩ := works K g (fun _ ↦ 0) (by simp [ellVal_zero]) init
    exact (block_shell (pr n) δ hζ).not_ge (each ⟨n,hn⟩)
  · intro below ι _ g x deep init
    obtain ⟨n,hn,ζ,pr,h,_⟩ := select_family K allowed below g x deep init
    exact ⟨n,hn,ζ,pr,h⟩

end Hearthline.FamilyBudget
