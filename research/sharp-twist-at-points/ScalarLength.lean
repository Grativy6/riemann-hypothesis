import MarkedTwist
import Lib.GaloisRep.Main.DivisibleSelmerModules
import Mathlib.Tactic

noncomputable section
open New New.Selmer Module Submodule Matrix.Module IsDiscreteValuationRing
open Hearthline.CyclicDatum Hearthline.MarkedTwist

namespace Hearthline.ScalarLength

variable {O : Type} [CommRing O]

def scalar (t : O) : Matrix Unit Unit O := fun _ _ ↦ t

private theorem kernel_test {B : Type} [AddCommGroup B] [Module O B] (t : O) (v : Unit → B) :
    v ∈ matrixKernel (scalar t) B ↔ t • v () = 0 := by
  simp [mem_matrixKernel, scalar]

private def kernelEquiv (t : O) (B : Type) [AddCommGroup B] [Module O B] :
    matrixKernel (scalar t) B ≃ₗ[O] torsionBy O B t where
  toFun v := ⟨v.val (), (kernel_test _ _).1 v.property⟩
  invFun b := ⟨fun _ ↦ b.val,(kernel_test _ _).2 b.property⟩
  left_inv v := Subtype.ext (funext fun i ↦ by cases i; rfl)
  right_inv b := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem scalar_minors (a t : O) : maximalMinors (scalar t) a = {t,a} := by
  ext v
  constructor
  · rintro ⟨f,rfl⟩
    change (((scalar t).fromRows (a • 1)).submatrix f id).det ∈ ({t,a} : Set O)
    rw [Matrix.det_unique]
    cases eq : f default with
    | inl i => simp [Matrix.submatrix_apply,eq,scalar]
    | inr i => cases i; simp [Matrix.submatrix_apply,eq]
  · rintro (rfl | rfl)
    · exact ⟨fun _ ↦ .inl (),by simp [Matrix.det_unique,scalar]⟩
    · exact ⟨fun _ ↦ .inr (),by simp [Matrix.det_unique]⟩

variable [DVR O]

/-- The scalar matrix has just two maximal minors, t and the coefficient level a. -/
theorem length_scalar_torsion {a : O} (ha : a ≠ 0) (t : O) :
    length O (torsionBy O (QuotSpan a) t) = min (addVal O a) (addVal O t) := by
  have least := isLeast_length_matrixKernel (scalar t) a (RingHom.id O) ha
  have same_matrix : (scalar t).map (RingHom.id O) = scalar t := by ext; rfl
  rw [same_matrix] at least
  have minleast : IsLeast ({addVal O t,addVal O a} : Set ℕ∞) (min (addVal O a) (addVal O t)) := by
    constructor
    · rcases le_total (addVal O a) (addVal O t) with h | h
      · simp [min_eq_left h]
      · simp [min_eq_right h]
    · rintro _ (rfl | rfl)
      · exact min_le_right _ _
      · exact min_le_left _ _
  rw [← (kernelEquiv t (QuotSpan a)).length_eq]
  have actual : IsLeast ({addVal O t, addVal O a} : Set ℕ∞)
      (length O (matrixKernel (scalar t) (QuotSpan a))) := by
    simpa [scalar_minors] using least
  exact actual.unique minleast

/-- The same character and the same rows work at both exponent one and exponent two.
Specialization uses the project's actual twist coordinate. -/
theorem selmer_length {R : Type} [CommRing R] [CharZero O] (d : Datum)
    (e : R →+* O) (t : O) (M : ℕ) (small : M ≤ 2) :
    length O (selmerAtPoint 17 M (fun _ : Unit ↦ d.char) (fun _ : G ↦ (1 : Matrix Unit Unit R))
      places (relations R d) e (fun _ ↦ t)) =
      min (addVal O ((17:O)^M)) (addVal O t) := by
  let a : O := ((17:ℕ) : O)^M
  have ha : a ≠ 0 := pow_ne_zero _ (by norm_num)
  have tors (b : QuotSpan a) : (289 : ℕ) • b = 0 := by
    apply nsmul_quot_eq_zero (ℓ := 17) (M := 2) _ b
    exact pow_dvd_pow (17:O) small
  change length O (system d e t (QuotSpan a)) = _
  rw [(readingEquiv d e t _ tors).length_eq,length_scalar_torsion ha]
  simp [a]

/-- At zero twist the full divisible-coefficient module has length v(289), even
when the finite quotient at the first power of 17 can see length only v(17). -/
theorem divisible_at_zero {R : Type} [CommRing R] [CharZero O] (d : Datum) (e : R →+* O) :
    length O (system d e 0 (DivisibleQuot O)) = addVal O (289:O) := by
  rw [(exactReadingEquiv d e 0 (DivisibleQuot O)).length_eq]
  have zero_top : torsionBy O (DivisibleQuot O) 0 = ⊤ := Submodule.eq_top_iff'.2 (fun x ↦ zero_smul _ x)
  rw [zero_top,top_inf_eq]
  let f := divQuot (289 : O)
  have ha : (289 : O) ≠ 0 := by norm_num
  have range_eq : f.range = torsionBy O (DivisibleQuot O) (289:O) := by
    ext v
    constructor
    · rintro ⟨b,rfl⟩
      change (289:O) • f b = 0
      rw [← map_smul,smul_quot_eq_zero_of_dvd dvd_rfl,map_zero]
    · intro h
      exact exists_divQuot_eq ha h
  rw [← range_eq,← (LinearEquiv.ofInjective f (divQuot_injective ha)).length_eq,length_quot_span_eq_addVal]

end Hearthline.ScalarLength
