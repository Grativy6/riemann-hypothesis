import ScalarGram
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.ZMod.Basic

namespace Hearthline.ScalarGram

/-- Cancelling a factor changes the modulus by its gcd with that factor. -/
theorem scaled_modEq_iff {m a x y : ℕ} (hm : 0 < m) :
    a * x ≡ a * y [MOD m] ↔ x ≡ y [MOD m / m.gcd a] := by
  refine ⟨Nat.ModEq.cancel_left_div_gcd hm, fun h ↦ ?_⟩
  have hscaled := h.mul_left' (m.gcd a)
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left m a)] at hscaled
  have hproduct := hscaled.mul_left (a / m.gcd a)
  simpa only [← Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right m a)] using hproduct

namespace Eighteen

open Matrix

local instance : StarRing (ZMod 18) := starRingOfComm

private theorem board_star (x : ZMod 18) : star x = x := rfl

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All endomorphisms preserving aI have an inverse on this board. -/
abbrev InverseCondition (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ZMod 18) : Prop :=
  ∀ M : Matrix ι ι (ZMod 18), Preserves a M → IsUnit M

/-- Every invertible endomorphism preserving aI has determinant of square one. -/
abbrev NormCondition (ι : Type*) [Fintype ι] [DecidableEq ι] (a : ZMod 18) : Prop :=
  ∀ M : Matrix ι ι (ZMod 18), Preserves a M → IsUnit M → star M.det * M.det = 1

private theorem unit_iff (d : ZMod 18) : IsUnit d ↔ d.val.Coprime 18 := by
  simpa using ZMod.isUnit_iff_coprime d.val 18

private theorem error_iff (a d : ZMod 18) :
    star d * d - 1 ∈ ann a ↔ (d * d - 1) * a = 0 := Iff.rfl

private theorem inverse_test (i : ι) (a : ZMod 18) :
    InverseCondition ι a ↔ ∀ d : ZMod 18, (d * d - 1) * a = 0 → d.val.Coprime 18 := by
  simpa only [InverseCondition, error_iff, unit_iff] using all_isUnit_iff_scalar i a

private theorem norm_test (i : ι) (a : ZMod 18) :
    NormCondition ι a ↔ ∀ d : ZMod 18, d.val.Coprime 18 →
      (d * d - 1) * a = 0 → d * d = 1 := by
  have h := all_norm_one_iff i a
  simp only [error_iff, unit_iff] at h
  simpa only [NormCondition, board_star] using h

/-- All four outcomes occur over the same ring, in every positive matrix size. -/
theorem four_rows (i : ι) :
    (InverseCondition ι 1 ∧ NormCondition ι 1) ∧
    (¬ InverseCondition ι 2 ∧ NormCondition ι 2) ∧
    (InverseCondition ι 3 ∧ ¬ NormCondition ι 3) ∧
    (¬ InverseCondition ι 6 ∧ ¬ NormCondition ι 6) := by
  simp only [inverse_test i, norm_test i]
  decide

/-- Reading equality after multiplying by three is exactly a reading modulo six. -/
example (x y : ℕ) : 3*x ≡ 3*y [MOD 18] ↔ x ≡ y [MOD 6] :=
  scaled_modEq_iff (by decide : 0 < 18)

/-- The matrix diag(3,1) keeps the determinant of 3I but changes its first entry from 3 to 9. -/
theorem same_determinant_different_entry :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 18) := diagonal ![3, 1]
    let J := (3 : ZMod 18) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 18))
    (Mᴴ * J * M).det = J.det ∧ J 0 0 = 3 ∧ (Mᴴ * J * M) 0 0 = 9 := by
  dsimp only
  simp only [det_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    board_star, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.diagonal_apply]
  decide

end Eighteen
end Hearthline.ScalarGram
