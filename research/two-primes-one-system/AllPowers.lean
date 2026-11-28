import Measurement
import LevelWindow

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen.Experiment

open Finset
open scoped NNReal ENNReal Classical

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {height : ℕ} (D : Experiment E height)

/-- The actual powered Galois character satisfies the complete small-twist predicate exactly
when its two local readings and its one group-ring test meet their budgets. -/
theorem measured_power (O : CoeffRing 17) (z : D.primes.places → intQpBar 17)
    (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height+1) = 1) (j : ℕ) :
    IsSmallTwist (D.T O) D.Y (1 / 6) D.primes.places (((D.polynomials O).twist (ζ := z) hz) ^ j) ↔
      meetsBudgetAndTest D.a (z D.primes.left ^ j) (z D.primes.right ^ j) := by
  rw [TwistPolynomials.twist_pow, D.measured]
  rfl

/-- At level `17^(h+1)`, some assignment on this same two-place frame works for every power
from one through `m` if and only if `m < 17^h`. -/
theorem window_iff (O : CoeffRing 17) (m : ℕ) :
    (∃ (z : D.primes.places → intQpBar 17) (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height+1) = 1),
      ∀ j ∈ Set.Icc 1 m, IsSmallTwist (D.T O) D.Y (1 / 6) D.primes.places
        (((D.polynomials O).twist (ζ := z) hz) ^ j)) ↔ m < 17 ^ height := by
  rw [← window_at_every_level D.order_a height m]
  constructor
  · rintro ⟨z, hz, all⟩
    exact ⟨z D.primes.left, z D.primes.right, Subtype.ext (hz _), Subtype.ext (hz _),
      fun j hj ↦ (D.measured_power O z hz j).1 (all j hj)⟩
  · rintro ⟨x, y, hx, hy, all⟩
    let z (v : D.primes.places) := if v.val = D.primes.first then x else y
    have hz (v : D.primes.places) : (z v : PadicAlgCl 17) ^ 17 ^ (height+1) = 1 := by
      by_cases he : v.val = D.primes.first
      · simpa [z, he] using congrArg Subtype.val hx
      · simpa [z, he] using congrArg Subtype.val hy
    refine ⟨z, hz, fun j hj ↦ (D.measured_power O z hz j).2 ?_⟩
    simpa [z, PairData.left, PairData.right, Ne.symm D.primes.distinct] using all j hj

/-- The first power that every bounded-order assignment fails. -/
theorem end_of_window (O : CoeffRing 17) (z : D.primes.places → intQpBar 17)
    (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height+1) = 1) :
    ¬ IsSmallTwist (D.T O) D.Y (1 / 6) D.primes.places
      (((D.polynomials O).twist (ζ := z) hz) ^ (17 ^ height)) := by
  rw [D.measured_power]
  apply fails_of_first_level
  · rw [← pow_mul, ← pow_succ]
    exact Subtype.ext (hz _)
  · rw [← pow_mul, ← pow_succ]
    exact Subtype.ext (hz _)

end New.Selmer.SupportAudit.Seventeen.Experiment
