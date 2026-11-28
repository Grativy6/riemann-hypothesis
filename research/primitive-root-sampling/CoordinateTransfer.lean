import New.Congruences.Selmer.RootsOfUnity

noncomputable section
open Finset Polynomial New New.Selmer
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.CoordinateTransfer

variable {p : ℕ} [ThePrime p]

def liftPoly (f : (intQpBar p)[X]) : MvPolynomial Unit (intQpBar p) :=
  f.eval₂ MvPolynomial.C (MvPolynomial.X ())

theorem eval_lift (f : (intQpBar p)[X]) (x : Unit → intQpBar p) :
    MvPolynomial.eval x (liftPoly f) = f.eval (x ()) := by
  change (MvPolynomial.eval₂Hom (RingHom.id _) x) (f.eval₂ MvPolynomial.C _) = _
  rw [Polynomial.hom_eval₂]
  simp [Polynomial.eval₂_eq_eval_map]

/-- A bound on the order before the polynomials are specified; the predicate gives
the allowed family sizes. Initial points can differ from one polynomial to another. -/
def scalarRule (p : ℕ) [ThePrime p] (sizes : ℕ → Prop) (ρ : ℚ≥0) (B : ℝ≥0) (H : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (g : ι → (intQpBar p)[X]) (x : ι → intQpBar p),
    sizes (Fintype.card ι) → (∀ i, (ρ:ℝ≥0) ≤ ellVal (x i).val) →
    (∑ i, ellVal ((g i).eval (x i)).val ≤ B) →
    ∃ ζ : intQpBar p, ζ^(p^H) = 1 ∧ ellVal (ζ-1).val ≤ (ρ:ℝ≥0) ∧
      ∀ i, ellVal ((g i).eval (ζ-1)).val ≤ ellVal ((g i).eval (x i)).val

def jointRule (p : ℕ) [ThePrime p] (sizes : ℕ → Prop) (ρ : ℚ≥0) (B : ℝ≥0) (H s₀ : ℕ) : Prop :=
  ∀ (σ ι : Type) [Fintype σ] [Fintype ι] (P : ι → MvPolynomial σ (intQpBar p)) (x : ι → σ → intQpBar p),
    Fintype.card σ ≤ s₀ → sizes (Fintype.card ι) → (∀ i j, (ρ:ℝ≥0) ≤ ellVal (x i j).val) →
    (∑ i, ellVal (MvPolynomial.eval (x i) (P i)).val ≤ B) →
    ∃ ζ : σ → intQpBar p, (∀ j, ζ j^(p^H) = 1) ∧ (∀ j, ellVal (ζ j-1).val ≤ (ρ:ℝ≥0)) ∧
      ∀ i, ellVal (MvPolynomial.eval (fun j ↦ ζ j-1) (P i)).val ≤ ellVal (MvPolynomial.eval (x i) (P i)).val

/-- With no loss in each individual reading, the same order bound can be used again
at each coordinate. Its value is independent of the number of coordinates. -/
theorem lift_coordinates {sizes : ℕ → Prop} {ρ : ℚ≥0} {B : ℝ≥0} {H : ℕ}
    (rule : scalarRule p sizes ρ B H) (s₀ : ℕ) : jointRule p sizes ρ B H s₀ := by
  intro σ ι _ _ P x _ count deep initial
  let read (i : ι) (y : σ → intQpBar p) := ellVal (MvPolynomial.eval y (P i)).val
  have step (s : Finset σ) : ∃ ζ : σ → intQpBar p,
      (∀ j ∈ s, ζ j^(p^H)=1) ∧ (∀ j ∈ s, ellVal (ζ j-1).val ≤ (ρ:ℝ≥0)) ∧
      ∀ i, read i (s.piecewise (fun j ↦ ζ j-1) (x i)) ≤ read i (x i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by simp,by simp,by simp⟩
    | insert j s hj ih =>
      obtain ⟨z,power,rad,paid⟩ := ih
      let y (i : ι) := s.piecewise (fun j ↦ z j-1) (x i)
      let g (i : ι) := freeCoordinate (y i) j (P i)
      have evaluate (i : ι) (a : intQpBar p) :
          ellVal ((g i).eval a).val = read i (Function.update (y i) j a) :=
        congrArg (fun z : intQpBar p ↦ ellVal z.val) (eval_freeCoordinate ..)
      have prior (i : ι) : ellVal ((g i).eval (y i j)).val = read i (y i) := by simp [evaluate]
      obtain ⟨w,hw,far,now⟩ := rule ι g (fun i ↦ y i j) count (fun i ↦ by simpa [y,hj] using deep i j)
        (by simpa only [prior] using (sum_le_sum fun i _ ↦ paid i).trans initial)
      have unchanged (k : σ) (hk : k ∈ s) : Function.update z j w k = z k :=
        Function.update_of_ne (ne_of_mem_of_not_mem hk hj) _ _
      have new_point (i : ι) : (insert j s).piecewise (fun k ↦ Function.update z j w k-1) (x i) =
          Function.update (y i) j (w-1) := by
        rw [piecewise_insert,Function.update_self,
          piecewise_congr s (fun k hk ↦ by rw [unchanged k hk]) (fun _ _ ↦ rfl)]
      refine ⟨Function.update z j w,?_,?_,fun i ↦ ?_⟩
      · simp +contextual [unchanged,hw,power]
      · rw [forall_mem_insert,Function.update_self]
        exact ⟨far,fun k hk ↦ by simpa only [unchanged k hk] using rad k hk⟩
      · rw [new_point,← evaluate]
        exact (now i).trans ((prior i).le.trans (paid i))
  obtain ⟨z,power,rad,each⟩ := step univ
  exact ⟨z,fun j ↦ power j (mem_univ _),fun j ↦ rad j (mem_univ _),fun i ↦ by simpa using each i⟩

theorem joint_iff_scalar {sizes : ℕ → Prop} {ρ : ℚ≥0} {B : ℝ≥0} {H s₀ : ℕ} (one : 1 ≤ s₀) :
    jointRule p sizes ρ B H s₀ ↔ scalarRule p sizes ρ B H := by
  refine ⟨?_,fun h ↦ lift_coordinates h s₀⟩
  intro works ι _ g x size deep init
  obtain ⟨z,hz,far,each⟩ := works Unit ι (fun i ↦ liftPoly (g i)) (fun i _ ↦ x i)
    (by simpa using one) size (fun i _ ↦ deep i) (by simpa only [eval_lift] using init)
  exact ⟨z (),hz (),far (),fun i ↦ by simpa only [eval_lift] using each i⟩

/-- Recover the positive exact order from the upper power and the finite valuation
bound. The trivial root has infinite valuation after subtracting one. -/
theorem recover_order {ρ : ℚ≥0} {H : ℕ} {ζ : intQpBar p} (power : ζ^(p^H)=1)
    (far : ellVal (ζ-1).val ≤ (ρ:ℝ≥0)) :
    ∃ n < H, IsPrimitiveRoot ζ (p^(n+1)) ∧ rootRadius p (n+1) ≤ ρ := by
  obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1 (orderOf_dvd_of_pow_eq_one power)
  cases k with
  | zero =>
    have h1 := orderOf_eq_one_iff.1 (eq.trans (pow_zero _))
    simp [h1,ellVal_zero] at far
  | succ n =>
    have prim : IsPrimitiveRoot ζ (p^(n+1)) := by simpa only [← eq] using IsPrimitiveRoot.orderOf ζ
    refine ⟨n,by omega,prim,?_⟩
    rw [ellVal_sub_one_eq_rootRadius (by omega) prim] at far
    exact_mod_cast far

theorem lift_order {H N : ℕ} (le : H ≤ N) {ζ : intQpBar p} (h : ζ^(p^H)=1) : ζ^(p^N)=1 := by
  rw [← Nat.add_sub_of_le le,pow_add,pow_mul,h,one_pow]

end Hearthline.CoordinateTransfer
