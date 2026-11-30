import ScaledEichler
import Lib.SiegelWeil.OneVector.FinitePlaceDensity

namespace Hearthline.ScaledEichler

open New New.Floors New.Floors.IntegralPlace Matrix Ring

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] {s : New.Shape}
  (T : s.Form A) {u : s.BesselIndex → A}

/-- On the unit branch the determinant of the actual scaled map is the conjugate of its last
entry divided by that entry. The ambient form only needs to be Hermitian. -/
theorem det_top_of_unit (hJ : T.splitGram.IsHermitian) (e : s.BesselIndex → A)
    (hd : star u ᵥ* T.splitGram = Pi.single (s.besselFrame s.top) 1)
    (hu : u (s.besselFrame s.top) = 0) (a : Aˣ) (ha : e (s.besselFrame s.top) = a.val) :
    (topEichlerMatrix T u e).det = a⁻¹.val * star a.val := by
  let j := s.besselFrame s.top
  let z : s.BesselIndex → A := Pi.single j 1
  let v := e - z
  let l := star u ᵥ* T.splitGram
  let m := star v ᵥ* T.splitGram
  let h (x y : s.BesselIndex → A) := star x ⬝ᵥ T.splitGram *ᵥ y
  let q := h v e - P.element * (h e e - h z z)
  have read (y : s.BesselIndex → A) : l ⬝ᵥ y = y j := by simp [l, hd, j]
  have last : e j = a.val := ha
  have h0 : l ⬝ᵥ u = 0 := (read u).trans hu
  have hv : l ⬝ᵥ v = a.val - 1 := by simp [read, v, z, last]
  have hm : m ⬝ᵥ u = star a.val - 1 := by
    change (star v ᵥ* T.splitGram) ⬝ᵥ u = _
    rw [← dotProduct_mulVec, ← hJ.star_dotProduct_mulVec_comm, dotProduct_mulVec]
    change star (l ⬝ᵥ v) = _
    rw [hv, star_sub, star_one]
  have matrix_eq : topEichlerMatrix T u e = 1 + vecMulVec u m -
      a⁻¹.val • vecMulVec (v + q • u) l := by
    change 1 + Ring.inverse (e j) • (vecMulVec (e j • u) m - vecMulVec (v + q • u) l) = _
    rw [last, Ring.inverse_unit, smul_sub, smul_vecMulVec, smul_smul, a.inv_mul, one_smul,
      add_sub_assoc]
  rw [matrix_eq]
  exact det_two_steps a q u v l m (star a.val) h0 hv hm

/-- At a nonunit entry the project's chosen ring inverse makes the move the identity. -/
theorem det_top_of_nonunit (e : s.BesselIndex → A) (hn : ¬ IsUnit (e (s.besselFrame s.top))) :
    (topEichlerMatrix T u e).det = 1 := by
  have hz : ¬IsUnit (e s.z) := by simpa using hn
  simp [topEichlerMatrix, Ring.inverse_non_unit _ hz]

/-- The scaled matrix is invertible at every e using only Hermitian symmetry of the Gram
matrix and the two coordinate identities. -/
theorem isUnit_top_matrix (hJ : T.splitGram.IsHermitian) (e : s.BesselIndex → A)
    (hd : star u ᵥ* T.splitGram = Pi.single (s.besselFrame s.top) 1)
    (hu : u (s.besselFrame s.top) = 0) : IsUnit (topEichlerMatrix T u e) := by
  apply (isUnit_iff_isUnit_det _).mpr
  by_cases h : IsUnit (e (s.besselFrame s.top))
  · obtain ⟨a, ha⟩ := h
    rw [det_top_of_unit T hJ e hd hu a ha.symm]
    exact a⁻¹.isUnit.mul a.isUnit.star
  · rw [det_top_of_nonunit T e h]
    exact isUnit_one

end Hearthline.ScaledEichler
