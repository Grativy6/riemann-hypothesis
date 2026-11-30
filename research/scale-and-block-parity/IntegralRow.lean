import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-! The multiplier condition for the content of a row, and how it differs from a row witness. -/

namespace Hearthline.IntegralRow

open Matrix

variable {A ι : Type*} [CommSemiring A] [Fintype ι]

/-- An integral row computing c supplies one direction of the multiplier criterion. -/
theorem row_implication (O : Subsemiring A) {r v : ι → A} {c u : A}
    (hr : ∀ i, r i ∈ O) (hrow : r ⬝ᵥ v = c) (hv : ∀ i, u * v i ∈ O) : c * u ∈ O := by
  rw [← hrow, dotProduct, Finset.sum_mul]
  exact O.sum_mem fun i _ ↦ by
    rw [mul_assoc, mul_comm (v i)]
    exact O.mul_mem (hr i) (hv i)

/-- With a row witness, the reverse implication for every multiplier is exactly integrality at
the single multiplier c⁻¹. -/
theorem all_multipliers_iff (O : Subsemiring A) {r v : ι → A} (c : Aˣ)
    (hr : ∀ i, r i ∈ O) (hrow : r ⬝ᵥ v = c.val) :
    (∀ u : A, (∀ i, u * v i ∈ O) ↔ c.val * u ∈ O) ↔ ∀ i, c⁻¹.val * v i ∈ O := by
  constructor
  · exact fun h ↦ (h c⁻¹.val).2 (by simp)
  · intro hv u
    refine ⟨row_implication O hr hrow, fun hu i ↦ ?_⟩
    have h := O.mul_mem hu (hv i)
    rwa [mul_mul_mul_comm, c.mul_inv, one_mul] at h

section TwoPolynomials

open Polynomial

abbrev R := Polynomial (Polynomial ℚ)
abbrev K := FractionRing R
noncomputable abbrev inc : R →+* K := algebraMap R K

/-- In Q(x,y), zx and zy being polynomials forces z itself to be a polynomial. -/
theorem two_variables (z : K) :
    z * inc X ∈ inc.range ∧ z * inc (C (X : Polynomial ℚ)) ∈ inc.range ↔ z ∈ inc.range := by
  constructor
  · rintro ⟨⟨p, hp⟩, ⟨q, hq⟩⟩
    have rel : C (X : Polynomial ℚ) * p = X * q := by
      apply (IsFractionRing.injective R K)
      change inc (_ * p) = inc (_ * q)
      rw [map_mul, map_mul, hp, hq]
      ring
    -- Setting the outer variable to zero gives y p(0,y) = 0.
    have ev := congrArg (fun f : R ↦ f.eval 0) rel
    have hp0 : p.eval 0 = 0 := by simpa using ev
    have hdiv : (X : R) ∣ p := X_dvd_iff.mpr (by rwa [coeff_zero_eq_eval_zero])
    obtain ⟨q', hq'⟩ := hdiv
    refine ⟨q', ?_⟩
    apply mul_right_cancel₀ (show inc (X : R) ≠ 0 from
      (map_ne_zero_iff _ (IsFractionRing.injective R K)).2 X_ne_zero)
    rw [← hp, hq', map_mul, mul_comm]
  · rintro ⟨p, rfl⟩
    exact ⟨⟨p * X, map_mul ..⟩, ⟨p * C X, map_mul ..⟩⟩

/-- No two polynomial coefficients express one as a combination of the two variables. -/
theorem no_row (a b : R) : a * X + b * C (X : Polynomial ℚ) ≠ 1 := by
  intro h
  have h0 := congrArg (fun f : R ↦ (f.eval 0).eval 0) h
  simp at h0

end TwoPolynomials
end Hearthline.IntegralRow
