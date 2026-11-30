import TauCeti.LinearAlgebra.Matrix.OneSubVecMulVec
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! Determinant of the two rank-one terms in the scaled Eichler transformation. -/

namespace Hearthline.ScaledEichler

open Matrix

variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]

/-- The two updates factor because the row l kills u. -/
theorem det_two_steps (a : Rˣ) (q : R) (u v l m : n → R) (b : R)
    (h0 : l ⬝ᵥ u = 0) (hl : l ⬝ᵥ v = a.val - 1) (hm : m ⬝ᵥ u = b - 1) :
    (1 + vecMulVec u m - a⁻¹.val • vecMulVec (v + q • u) l).det = a⁻¹.val * b := by
  have hcross : vecMulVec (v + q • u) l * vecMulVec u m = 0 := by
    simp [vecMulVec_mul_vecMulVec, h0]
  have hfactor : 1 + vecMulVec u m - a⁻¹.val • vecMulVec (v + q • u) l =
      (1 + (-a⁻¹.val) • vecMulVec (v + q • u) l) * (1 + (1 : R) • vecMulVec u m) := by
    simp [Matrix.add_mul, Matrix.mul_add, hcross]
    abel
  rw [hfactor, det_mul, TauCeti.det_one_add_smul_vecMulVec, TauCeti.det_one_add_smul_vecMulVec,
    dotProduct_add, dotProduct_smul, h0, smul_zero, add_zero, hl, hm]
  simp only [one_mul]
  linear_combination -b * a.inv_mul

end Hearthline.ScaledEichler
