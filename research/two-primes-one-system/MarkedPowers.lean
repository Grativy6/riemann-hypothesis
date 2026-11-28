import AllPowers
import MatchedWitness

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen

open Finset
open scoped ENNReal NNReal Classical

/-- Distinct seventeenth roots of unity are exactly one seventeenth-root depth apart. -/
theorem depth_of_distinct_roots {x a : intQpBar 17} (hx : x ^ 17 = 1)
    (ha : IsPrimitiveRoot a (17 ^ 1)) (hne : x ≠ a) :
    ellVal (x - a).val = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
  have ha17 : a ^ 17 = 1 := ha.pow_eq_one
  let r := x * a ^ 16
  have product : a * r = x := by
    calc a * r = x * a ^ 17 := by dsimp [r]; ring
         _ = x := by rw [ha17, mul_one]
  have rpower : r ^ 17 = 1 := by simp [r, mul_pow, pow_right_comm a 16 17, hx, ha17]
  have rne : r ≠ 1 := by
    intro h
    exact hne (product.symm.trans (by rw [h, mul_one]))
  have ord : orderOf r = 17 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 17)).1 (orderOf_dvd_of_pow_eq_one rpower)).resolve_left
      (fun h ↦ rne (orderOf_eq_one_iff.1 h))
  have prim : IsPrimitiveRoot r (17 ^ 1) := by simpa [ord] using IsPrimitiveRoot.orderOf r
  rw [show x - a = a * (r - 1) by rw [mul_sub, product, mul_one], ellVal_val_mul,
    ellVal_eq_zero_iff_isUnit.2 (ha.isUnit (by decide)), zero_add, depth17 prim]

namespace Experiment

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] (D : Experiment E)

/-- For a first coordinate of order 17 and a second of order 289, the local budget rejects
multiples of 17 and the independent system rejects precisely the hits on its marked root. -/
theorem mixed_power_iff (O : CoeffRing 17) (c : intQpBar 17) (hc : IsPrimitiveRoot c (17 ^ 1)) (j : ℕ) :
    IsSmallTwist (D.T O) D.Y (1 / 6) D.primes.places ((D.ψ c hc) ^ j) ↔
      ¬ 17 ∣ j ∧ c ^ j ≠ D.a := by
  refine (D.measured_power O (D.coordinates c) (D.root_orders c hc) j).trans ?_
  rw [show D.coordinates c D.primes.left = c by simp [coordinates, PairData.left],
    show D.coordinates c D.primes.right = D.b by simp [coordinates, PairData.right, Ne.symm D.primes.distinct]]
  by_cases divides : 17 ∣ j
  · have hone : c ^ j = 1 := orderOf_dvd_iff_pow_eq_one.1 (by simpa [← hc.eq_orderOf] using divides)
    simp [meetsBudgetAndTest, hone, ellVal_zero, divides]
  · have hp : Nat.Prime 17 := by decide
    have hcop := hp.coprime_iff_not_dvd.2 divides
    have cj := hc.pow_of_coprime j (by simpa using hcop.symm)
    have bj := D.order_b.pow_of_coprime j (hcop.symm.pow_right 2)
    have allowable : (2 : ℝ≥0) * (1 / 16 + 1 / 272) ≤ 1 / 6 := by
      rw [show (2 : ℝ≥0) * (1 / 16 + 1 / 272) = 9 / 68 by norm_num,
        div_le_div_iff₀ (by norm_num) (by norm_num)]
      norm_num
    constructor
    · rintro ⟨-, reading⟩
      refine ⟨divides, fun hit ↦ ?_⟩
      simp [hit, ellVal_zero] at reading
    · rintro ⟨-, miss⟩
      refine ⟨?_, ?_⟩
      · rw [depth17 cj, depth289 bj]
        exact_mod_cast allowable
      · rw [depth_of_distinct_roots cj.pow_eq_one D.order_a miss]
        exact le_add_of_nonneg_right zero_le

theorem square_hits_at_nine (O : CoeffRing 17) :
    ¬ IsSmallTwist (D.T O) D.Y (1 / 6) D.primes.places ((D.ψ (D.a ^ 2) D.square_order) ^ 9) := by
  have hit : (D.a ^ 2) ^ 9 = D.a := by
    rw [← pow_mul, show 2 * 9 = 17 + 1 by decide, pow_succ, show D.a ^ 17 = 1 from D.order_a.pow_eq_one,
      one_mul]
  exact fun ok ↦ ((D.mixed_power_iff O _ D.square_order 9).1 ok).2 hit

end Experiment
end New.Selmer.SupportAudit.Seventeen
