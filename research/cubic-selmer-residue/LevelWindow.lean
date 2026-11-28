import OrderCosts

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen

open scoped NNReal ENNReal

/-- The two numbers in the exact small-twist criterion for the singleton system. -/
def meetsBudgetAndTest (a x y : intQpBar 17) : Prop :=
  2 * (ellVal (x - 1).val + ellVal (y - 1).val) ≤ ((1 / 6 : ℝ≥0) : ℝ≥0∞) ∧
    ellVal (x - a).val ≤ ((1 / 16 : ℝ≥0) : ℝ≥0∞) + ((1 / 6 : ℝ≥0) : ℝ≥0∞)

theorem passes_of_small_depths {a x y : intQpBar 17} (ha : IsPrimitiveRoot a (17 ^ 1))
    (hx : ellVal (x - 1).val ≤ ((1 / 272 : ℝ≥0) : ℝ≥0∞))
    (hy : ellVal (y - 1).val ≤ ((1 / 272 : ℝ≥0) : ℝ≥0∞)) : meetsBudgetAndTest a x y := by
  constructor
  · have cost := mul_le_mul_right (add_le_add hx hy) 2
    refine cost.trans ?_
    exact_mod_cast (show (2 : ℝ≥0) * (1 / 272 + 1 / 272) ≤ 1 / 6 by
      rw [show (2 : ℝ≥0) * (1 / 272 + 1 / 272) = 1 / 68 by norm_num,
        div_le_div_iff₀ (by norm_num) (by norm_num)]
      norm_num)
  · have sep : ((1 / 272 : ℝ≥0) : ℝ≥0∞) < ellVal (a - 1).val := by
      rw [depth17 ha, ENNReal.coe_lt_coe]
      exact (div_lt_div_iff₀ (by norm_num) (by norm_num)).2 (by norm_num)
    have hread : ellVal (x - a).val = ellVal (x - 1).val := by
      rw [show x - a = (x - 1) - (a - 1) by ring,
        ellVal_sub_eq_min_of_ne (hx.trans_lt sep).ne, min_eq_left (hx.trans sep.le)]
    exact (hread.trans_le (hx.trans (sep.le.trans_eq (depth17 ha)))).trans (le_add_of_nonneg_right zero_le)

theorem fails_of_first_level {a x y : intQpBar 17} (hx : x ^ 17 = 1) (hy : y ^ 17 = 1) :
    ¬ meetsBudgetAndTest a x y := by
  intro h
  have bound := (mul_le_mul_right (add_le_add (first_floor hx) (first_floor hy)) 2).trans h.1
  have impossible : (2 : ℝ) * (1 / 16 + 1 / 16) ≤ 1 / 6 := by exact_mod_cast bound
  norm_num at impossible

/-- With coordinate orders dividing `17^(h+1)`, the largest initial run under these two
measurements ends immediately before exponent `17^h`. The arithmetic statement
does not assert that the same finite places support arbitrary levels. -/
theorem window_at_every_level {a : intQpBar 17} (ha : IsPrimitiveRoot a (17 ^ 1)) (h m : ℕ) :
    (∃ x y : intQpBar 17, x ^ 17 ^ (h+1) = 1 ∧ y ^ 17 ^ (h+1) = 1 ∧
      ∀ j ∈ Set.Icc 1 m, meetsBudgetAndTest a (x ^ j) (y ^ j)) ↔ m < 17 ^ h := by
  constructor
  · rintro ⟨x, y, hx, hy, all⟩
    by_contra! hm
    have xlow : (x ^ 17 ^ h) ^ 17 = 1 := by rwa [← pow_mul, ← pow_succ]
    have ylow : (y ^ 17 ^ h) ^ 17 = 1 := by rwa [← pow_mul, ← pow_succ]
    exact fails_of_first_level xlow ylow (all (17 ^ h) ⟨Nat.one_le_pow _ _ (by decide), hm⟩)
  · intro hm
    obtain ⟨u, hu⟩ := exists_isPrimitiveRoot_pow (ℓ := 17) (h+1)
    refine ⟨u, u, hu.pow_eq_one, hu.pow_eq_one, fun j hj ↦ ?_⟩
    have hpower : (u ^ j) ^ 17 ^ (h+1) = 1 := by rw [pow_right_comm, hu.pow_eq_one, one_pow]
    have survives : (u ^ j) ^ 17 ≠ 1 := by
      intro done
      have divides := orderOf_dvd_of_pow_eq_one (show u ^ (j*17) = 1 by rwa [pow_mul])
      rw [← hu.eq_orderOf] at divides
      have below : j * 17 < 17 ^ (h+1) := by
        rw [pow_succ]
        exact Nat.mul_lt_mul_of_pos_right (hj.2.trans_lt hm) (by decide)
      exact (not_le_of_gt below) (Nat.le_of_dvd (Nat.mul_pos hj.1 (by decide)) divides)
    exact passes_of_small_depths ha (upper_depth hpower survives) (upper_depth hpower survives)

end New.Selmer.SupportAudit.Seventeen
