module

public import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The modulus and count for detecting Tate-twist cocycles

A common multiple of the conductor `N` and the coefficient prime `l` suffices once it exceeds
two. At this modulus `M`, let `d = φ M`. If the `c` detecting points over the cyclotomic field
cost at least `l ^ c` in the ray quotient, `detector_count_le` bounds the total `d + c`.
-/

@[expose] public section

namespace New.OddPart

open Nat

/-- The least common multiple of `N` and `l` above two. At level two use the next multiple, four. -/
def detectorLevel (N l : ℕ) : ℕ := if N.lcm l ≤ 2 then 4 else N.lcm l

lemma detectorLevel_spec {N l : ℕ} [NeZero N] (prime : l.Prime) :
    N ∣ detectorLevel N l ∧ l ∣ detectorLevel N l ∧ 2 < detectorLevel N l ∧
      detectorLevel N l ≤ max 4 (N * l) := by
  have pos := Nat.lcm_pos (NeZero.pos N) prime.pos
  have dvd := Nat.dvd_lcm_right N l
  have le := Nat.le_of_dvd pos dvd
  unfold detectorLevel
  split_ifs with small
  · have eq : N.lcm l = 2 := by have := prime.two_le; omega
    rw [eq] at dvd
    refine ⟨(Nat.dvd_lcm_left N l).trans ?_, dvd.trans (by decide), by decide, le_max_left _ _⟩
    rw [eq]; decide
  · exact ⟨Nat.dvd_lcm_left _ _, dvd, by omega,
      (@Nat.lcm_le_mul N l (NeZero.pos N) prime.pos).trans (le_max_right _ _)⟩

private lemma double_le_two_pow (y : ℕ) : 2 * y ≤ 2 ^ y := by
  cases y with
  | zero => decide
  | succ k =>
    rw [pow_succ, mul_comm 2]
    exact Nat.mul_le_mul_right 2 (show k + 1 ≤ 2 ^ k from k.lt_two_pow_self)

/-- Let `M = detectorLevel N l` and `d = φ M`. If `N ≤ y`, the prime `l ≤ y²`, and
`l ^ c ≤ (2 M) ^ (d (d + 1)) · l ^ (3 d)`, then `d + c ≤ 2 y⁶`. For `l ≥ 2y` use
`2M ≤ l²`. For `l < 2y` the modulus itself is below `2y²`. -/
lemma detector_count_le {N l y c : ℕ} [NeZero N] (hp : l.Prime) (hN : N ≤ y) (hl : l ≤ y ^ 2)
    (cost : let M := detectorLevel N l; let d := φ M
      l ^ c ≤ (2 * M) ^ (d * (d + 1)) * l ^ (3 * d)) :
    φ (detectorLevel N l) + c ≤ 2 * y ^ 6 := by
  let M := detectorLevel N l
  let d := φ M
  change l ^ c ≤ (2 * M) ^ (d * (d + 1)) * l ^ (3 * d) at cost
  change d + c ≤ 2 * y ^ 6
  obtain ⟨-, -, large, bound⟩ := detectorLevel_spec (N := N) hp
  change 2 < M at large
  change M ≤ max 4 (N * l) at bound
  have hy : 2 ≤ y := by
    by_contra! small
    have := Nat.pow_le_pow_left (by omega : y ≤ 1) 2
    have := hp.two_le
    omega
  have strict : l < y ^ 2 := lt_of_le_of_ne hl fun eq ↦
    Nat.not_prime_mul (by omega : y ≠ 1) (by omega : y ≠ 1) (by simpa [eq, pow_two] using hp)
  -- Two bounds for max 4 (N*l). The first compares the level itself with a box;
  -- the second compares twice the level with a power of l.
  have width (b : ℕ) (four : 6 ≤ y * b) (step : l + 1 ≤ b) : M + 2 ≤ y * b := by
    have prod : N * l + 2 ≤ y * b := calc
      N * l + 2 ≤ y * l + y := Nat.add_le_add (Nat.mul_le_mul_right l hN) hy
      _ = y * (l + 1) := by ring
      _ ≤ y * b := Nat.mul_le_mul_left _ step
    omega
  have power_bound (u : ℕ) (four : 8 ≤ l ^ (u + 1)) (step : 2 * y ≤ l ^ u) :
      2 * M ≤ l ^ (u + 1) := by
    have prod : 2 * (N * l) ≤ l ^ (u + 1) := by
      rw [← mul_assoc, pow_succ]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 hN).trans step)
    omega
  -- Each retained cyclic factor contributes at least one base-l digit.
  have digits (a : ℕ) (read : 2 * M ≤ l ^ a) : c ≤ a * (d * (d + 1)) + 3 * d := by
    apply (Nat.pow_le_pow_iff_right hp.one_lt).1
    calc l ^ c ≤ (2 * M) ^ (d * (d + 1)) * l ^ (3 * d) := cost
         _ ≤ (l ^ a) ^ (d * (d + 1)) * l ^ (3 * d) := by gcongr
         _ = _ := by rw [← pow_mul, ← pow_add]
  have degree_lt : d < M := Nat.totient_lt M (by omega)
  have cube_bound : M + 2 ≤ y ^ 3 := by
    rw [show y ^ 3 = y * y ^ 2 by ring]
    exact width _ ((by decide : 6 ≤ 2 * 2 ^ 2).trans
      (Nat.mul_le_mul hy (Nat.pow_le_pow_left hy 2))) strict
  by_cases high : 2 * y ≤ l
  · have read : 2 * M ≤ l ^ 2 := power_bound 1
      ((by decide : 8 ≤ 4 ^ 2).trans (Nat.pow_le_pow_left (by omega : 4 ≤ l) 2))
      (by simpa using high)
    calc d + c ≤ 2 * (d + 2) ^ 2 := by nlinarith [digits 2 read]
         _ ≤ 2 * (y ^ 3) ^ 2 := by gcongr; omega
         _ = _ := by ring
  · have square_bound : M + 2 ≤ 2 * y ^ 2 := by
      rw [show 2 * y ^ 2 = y * (2 * y) by ring]
      exact width _ ((by decide : 6 ≤ 2 * 4).trans
        (Nat.mul_le_mul hy (by omega : 4 ≤ 2 * y))) (by omega)
    have read : 2 * M ≤ l ^ (y + 1) := power_bound y
      ((by decide : 8 ≤ 2 ^ 3).trans
        ((Nat.pow_le_pow_right (by decide) (by omega : 3 ≤ y + 1)).trans
          (Nat.pow_le_pow_left hp.two_le _)))
      ((double_le_two_pow y).trans (Nat.pow_le_pow_left hp.two_le y))
    have count := digits (y + 1) read
    by_cases two : y = 2
    · subst y
      have small : d ≤ 5 := by norm_num at cube_bound; omega
      calc d + c ≤ d + (3 * (d * (d + 1)) + 3 * d) := by omega
           _ ≤ 5 + (3 * (5 * (5 + 1)) + 3 * 5) := by gcongr
           _ ≤ _ := by decide
    · have y3 : 3 ≤ y := by omega
      have coeff : 4 * (y + 1) ≤ 2 * y ^ 2 := by nlinarith [Nat.mul_le_mul_right y y3]
      calc d + c ≤ (y + 1) * (d + 2) ^ 2 := by nlinarith [Nat.mul_le_mul_right d hy]
           _ ≤ (y + 1) * (2 * y ^ 2) ^ 2 := by gcongr; omega
           _ = (4 * (y + 1)) * y ^ 4 := by ring
           _ ≤ (2 * y ^ 2) * y ^ 4 := Nat.mul_le_mul_right _ coeff
           _ = _ := by ring

end New.OddPart
