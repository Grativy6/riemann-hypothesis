import ShellIndices
import SampleInterpolation

noncomputable section
open Finset Polynomial New New.Selmer Hearthline.ShellIndices
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.CyclotomicNodes

variable {p : ℕ} [ThePrime p]

def node (ω : intQpBar p) (i : ℕ) : intQpBar p := ω^(exponent p i)-1
abbrev radius (p n : ℕ) := ((rootRadius p (n+1) : ℝ≥0) : ℝ≥0∞)

theorem primitive_exp {n : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1))) (i : ℕ) :
    IsPrimitiveRoot (ω^(exponent p i)) (p^(n+1)) :=
  prim.pow_of_coprime _ ((exp_coprime (Fact.out : p.Prime) i).pow_right _)

theorem node_val {n : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1))) (i : ℕ) :
    ellVal (node ω i).val = radius p n :=
  ellVal_sub_one_eq_rootRadius (by omega) (primitive_exp prim i)

theorem node_injOn {n : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1))) :
    Set.InjOn (node ω) (range (width p n)) := by
  intro i hi j hj eq
  have hp := (Fact.out : p.Prime).one_lt
  exact exp_injective hp (prim.pow_inj (exp_lt hp (mem_range.1 hi)) (exp_lt hp (mem_range.1 hj))
    (sub_left_injective eq))

theorem all_nodes {n : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1))) :
    (range (width p n)).image (fun i ↦ ω^(exponent p i)) = primitiveRoots (p^(n+1)) (intQpBar p) := by
  classical
  have prime : p.Prime := Fact.out
  apply eq_of_subset_of_card_le
  · rintro _ h
    obtain ⟨i,_,rfl⟩ := mem_image.1 h
    exact (mem_primitiveRoots (pow_pos prime.pos _)).2 (primitive_exp prim i)
  · have distinct : Set.InjOn (fun i ↦ ω^(exponent p i)) (range (width p n)) :=
      fun _ hi _ hj eq ↦ node_injOn prim hi hj (congrArg (·-1) eq)
    rw [card_image_of_injOn distinct,card_range,prim.card_primitiveRoots,Nat.totient_prime_pow_succ prime]
    simp [width,mul_comm]

private theorem pair_val_lt {n i j : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (hij : i < j) (hj : j < width p n) :
    ellVal (node ω j - node ω i).val = (pair p n i j : ℝ≥0∞) * radius p n := by
  have hp : p.Prime := Fact.out
  let k := exponent p j - exponent p i
  have less := exp_strict hp.one_lt hij
  have kn : k ≠ 0 := Nat.sub_ne_zero_of_lt less
  have kd : p^(padicValNat p k) ∣ k := by rw [Nat.padicValNat_def];exact pow_multiplicity_dvd p k
  have bound : padicValNat p k ≤ n := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).1 <|
    (Nat.le_of_dvd (Nat.pos_of_ne_zero kn) kd).trans_lt ((Nat.sub_le ..).trans_lt (exp_lt hp.one_lt hj)))
  have factor : node ω j-node ω i = (ω^(exponent p i))*(ω^k-1) := by
    rw [node,node,mul_sub,mul_one,←pow_add,show exponent p i+k=exponent p j by dsimp [k];omega]
    ring
  have u := (prim.isUnit (pow_ne_zero _ hp.ne_zero)).pow (exponent p i)
  rw [factor,ellVal_val_mul,ellVal_eq_zero_iff_isUnit.2 u,zero_add,
    ellVal_pow_sub_one_of_isPrimitiveRoot prim kn bound,pair_is_power hp hij hj,radius,coe_rootRadius]

theorem pair_val {n i j : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (hi : i < width p n) (hj : j < width p n) (hne : i ≠ j) :
    ellVal (node ω j - node ω i).val = (pair p n i j : ℝ≥0∞) * radius p n := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact pair_val_lt prim h hj
  · rw [← neg_sub (node ω i) (node ω j),ellVal_neg,pair_comm]
    exact pair_val_lt prim h hi

/-- The valuation of any product of differences from these nodes is the integer
sum of the pair weights divided by the number of primitive roots. -/
theorem product_val {n j : ℕ} {ω : intQpBar p} (prim : IsPrimitiveRoot ω (p^(n+1)))
    (hj : j < width p n) (s : Finset ℕ) (inside : ∀ i ∈ s, i < width p n) (skip : j ∉ s) :
    ellVal (∏ i ∈ s, (node ω j - node ω i)).val =
      ((∑ i ∈ s, pair p n i j : ℕ) : ℝ≥0∞) * radius p n := by
  rw [ellVal_prod]
  simp only [Nat.cast_sum,sum_mul]
  exact sum_congr rfl fun i hi ↦ pair_val prim (inside i hi) hj (fun eq ↦ skip (eq ▸ hi))

end Hearthline.CyclotomicNodes
