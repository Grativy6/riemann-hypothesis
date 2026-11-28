import PairInputs
import Lib.General.NumberTheory.GaussValuation

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen
open scoped NNReal ENNReal

theorem depth17 {a : intQpBar 17} (ha : IsPrimitiveRoot a (17 ^ 1)) :
    ellVal (a - 1).val = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
  rw [ellVal_sub_one_of_isPrimitiveRoot (h := 0) ha, show Nat.totient (17 ^ (0 + 1)) = 16 by decide]
  norm_num

theorem depth289 {a : intQpBar 17} (ha : IsPrimitiveRoot a (17 ^ 2)) :
    ellVal (a - 1).val = ((1 / 272 : ℝ≥0) : ℝ≥0∞) := by
  have phi : Nat.totient (17 ^ (1 + 1)) = 272 := by
    rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 17)]
    decide
  rw [ellVal_sub_one_of_isPrimitiveRoot (h := 1) ha, phi]
  norm_num

theorem first_floor {u : intQpBar 17} (hu : u ^ 17 = 1) :
    ((1 / 16 : ℝ≥0) : ℝ≥0∞) ≤ ellVal (u - 1).val := by
  obtain none | full := (Nat.dvd_prime (by decide : Nat.Prime 17)).1 (orderOf_dvd_of_pow_eq_one hu)
  · simp [orderOf_eq_one_iff.1 none, ellVal_zero]
  · exact (depth17 (by simpa [full] using IsPrimitiveRoot.orderOf u)).ge

/-- A 17-power root still nontrivial after the seventeenth power has order at least 289. -/
theorem upper_depth {z : intQpBar 17} {n : ℕ} (hz : z ^ 17 ^ n = 1) (hmore : z ^ 17 ≠ 1) :
    ellVal (z - 1).val ≤ ((1 / 272 : ℝ≥0) : ℝ≥0∞) := by
  have p : Nat.Prime 17 := by decide
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow p).1 (orderOf_dvd_of_pow_eq_one hz)
  cases k with
  | zero => simp [orderOf_eq_one_iff.1 (hk.trans (pow_zero _))] at hmore
  | succ k =>
    cases k with
    | zero => exact (hmore (orderOf_dvd_iff_pow_eq_one.1 (by simp [hk]))).elim
    | succ k =>
      have primitive : IsPrimitiveRoot z (17 ^ (k+1+1)) := by simpa [hk] using IsPrimitiveRoot.orderOf z
      rw [ellVal_sub_one_of_isPrimitiveRoot primitive]
      have lower : 272 ≤ Nat.totient (17 ^ (k + 1 + 1)) := by
        rw [Nat.totient_prime_pow_succ p]
        have hp : 17 ^ 1 ≤ 17 ^ (k+1) := Nat.pow_le_pow_right (by decide) (by omega)
        exact Nat.mul_le_mul_right 16 hp
      have hscalar : (272 : ℝ≥0∞) ≤ (Nat.totient (17 ^ (k+1+1)) : ℝ≥0∞) := by exact_mod_cast lower
      calc (Nat.totient (17 ^ (k+1+1)) : ℝ≥0∞)⁻¹ ≤ (272 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.2 hscalar
        _ = _ := by norm_num

end New.Selmer.SupportAudit.Seventeen
