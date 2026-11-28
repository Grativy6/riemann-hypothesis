import MatchedWitness
import AllPowers

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen.Concrete

open scoped ENNReal NNReal Classical
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where
  mod_eight := by decide
private abbrev E := QuadField 7
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra
private def O : CoeffRing 17 := ⟨_, ⟨(⊥ : FiniteGaloisIntermediateField ℚ_[17] (PadicAlgCl 17)), rfl⟩⟩

/-- On the same two nonempty auxiliary pairs in the specified field, one singleton system
separates the two inputs even though their local costs and failure of the old budget agree. -/
theorem two_characters_one_test :
    ∃ D : Experiment E,
      (¬ placesDividing E 17 ⊆ (↑D.S₀ : Set (FinPlace E))) ∧
      D.primes.places.card = 2 ∧
      IsSmallTwist (D.T O) D.Y (1 / 6) D.primes.places (D.ψ (D.a ^ 2) D.square_order) ∧
      (∀ ε : ℝ≥0, ¬ IsSmallTwist (D.T O) D.Y ε D.primes.places (D.ψ D.a D.order_a)) ∧
      (∀ c : intQpBar 17, IsPrimitiveRoot c (17 ^ 1) →
        2 * ∑ v : D.primes.places, ellVal (D.coordinates c v - 1).val = ((9 / 68 : ℝ≥0) : ℝ≥0∞)) ∧
      (¬ ∃ r : ℝ≥0, 4 * r ≤ 1 / 6 ∧ ∀ v, ellVal (D.coordinates (D.a ^ 2) v - 1).val ≤ r) := by
  obtain ⟨D⟩ := exists_experiment (E := E)
  exact ⟨D, by simpa [Experiment.S₀] using D.anchor.missed, by simp [PairData.places, D.primes.distinct],
    D.good O, D.bad O, D.cost, D.no_uniform_budget _ D.square_order⟩

/-- Each positive level has actual auxiliary data. The two places may vary with the level;
for each chosen frame the equivalence holds for every window length. -/
theorem sharp_for_each_level (height : ℕ) :
    ∃ D : Experiment E height, ∀ m : ℕ,
      (∃ (z : D.primes.places → intQpBar 17)
          (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height + 1) = 1),
        ∀ j ∈ Set.Icc 1 m, IsSmallTwist (D.T O) D.Y (1 / 6) D.primes.places
          (((D.polynomials O).twist (ζ := z) hz) ^ j)) ↔ m < 17 ^ height := by
  obtain ⟨D⟩ := exists_experiment (E := E) height
  exact ⟨D, D.window_iff O⟩

end New.Selmer.SupportAudit.Seventeen.Concrete
