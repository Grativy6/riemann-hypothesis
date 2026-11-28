import WitnessData
import SupportFacts
import ExactLocalCost

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen

open Finset MvPolynomial
open scoped ENNReal NNReal Classical

namespace Experiment

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] (D : Experiment E)

def coordinates (a : intQpBar 17) (v : D.primes.places) : intQpBar 17 :=
  if v.val = D.primes.first then a else D.b

lemma root_orders (a : intQpBar 17) (ha : IsPrimitiveRoot a (17 ^ 1)) (v : D.primes.places) :
    (D.coordinates a v : PadicAlgCl 17) ^ 17 ^ 2 = 1 := by
  have haN : a ^ 17 ^ 2 = 1 := by
    rw [show 17 ^ 2 = 17 ^ 1 * 17 by decide, pow_mul, ha.pow_eq_one, one_pow]
  by_cases hv : v.val = D.primes.first
  · simpa [coordinates, hv] using congrArg Subtype.val haN
  · simpa [coordinates, hv] using congrArg Subtype.val D.order_b.pow_eq_one

abbrev ψ (a : intQpBar 17) (ha : IsPrimitiveRoot a (17 ^ 1)) : Gal(Ω/E) →* PadicAlgCl 17 :=
  pointChar D.primes.chars (fun v ↦ (D.coordinates a v : PadicAlgCl 17)) (D.root_orders a ha)

lemma read (a : intQpBar 17) (ha : IsPrimitiveRoot a (17 ^ 1)) :
    groupRingEval (D.ψ a ha) ((D.Y ()).element D.primes.places) =
      (a : PadicAlgCl 17) - D.a := by
  change groupRingEval _ (testElement _ D.idele D.a) = _
  rw [read_testElement (D.primes.fromU1 _ (D.root_orders a ha)) D.artin, D.primes.value_at_left]
  simp [coordinates, PairData.left]

lemma cost (a : intQpBar 17) (ha : IsPrimitiveRoot a (17 ^ 1)) :
    2 * ∑ v : D.primes.places, ellVal (D.coordinates a v - 1).val =
      ((9 / 68 : ℝ≥0) : ℝ≥0∞) := by
  let f (w : FinPlace E) : ℝ≥0∞ := if w = D.primes.first then ellVal (a - 1).val else ellVal (D.b - 1).val
  have reindex : ∑ v : D.primes.places, ellVal (D.coordinates a v - 1).val = ∑ w ∈ D.primes.places, f w := by
    rw [← D.primes.places.sum_coe_sort f]
    exact sum_congr rfl fun v _ ↦ by by_cases hv : v.val = D.primes.first <;> simp [f, coordinates, hv]
  rw [reindex]
  simp only [PairData.places, D.primes.distinct, mem_singleton, not_false_eq_true, sum_insert, sum_singleton,
    f, ite_true, ite_eq_right (Ne.symm D.primes.distinct), depth17 ha, depth289 D.order_b]
  exact_mod_cast (show (2 : ℝ≥0) * (1 / 16 + 1 / 272) = 9 / 68 by norm_num)

lemma square_read : ellVal ((D.a ^ 2 - D.a).val) = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
  rw [show D.a ^ 2 - D.a = D.a * (D.a - 1) by ring, ellVal_val_mul,
    ellVal_eq_zero_iff_isUnit.2 (D.order_a.isUnit (by decide)), zero_add, depth17 D.order_a]

lemma square_order : IsPrimitiveRoot (D.a ^ 2) (17 ^ 1) := D.order_a.pow_of_coprime 2 (by decide)

theorem no_uniform_budget (a : intQpBar 17) (ha : IsPrimitiveRoot a (17 ^ 1)) :
    ¬ ∃ r : ℝ≥0, 4 * r ≤ 1 / 6 ∧ ∀ v, ellVal (D.coordinates a v - 1).val ≤ r := by
  rintro ⟨r, hr, hfar⟩
  have hl : (1 / 16 : ℝ≥0) ≤ r := by
    have h := hfar D.primes.left
    rw [show D.coordinates a D.primes.left = a by simp [coordinates, PairData.left], depth17 ha] at h
    exact ENNReal.coe_le_coe.1 h
  have hle : (4 : ℝ≥0) * (1 / 16) ≤ 1 / 6 := (mul_le_mul_right hl 4).trans hr
  have hh : (4 : ℝ) * (1 / 16) ≤ 1 / 6 := by exact_mod_cast hle
  norm_num at hh

/-- Squaring only the first coordinate keeps the order and the cost while moving the value
away from the specific root where the one system vanishes. -/
theorem good (O : CoeffRing 17) :
    IsSmallTwist (D.T O) D.Y (1 / 6) D.primes.places (D.ψ (D.a ^ 2) D.square_order) := by
  apply (D.polynomials O).isSmallTwist_twist_of_total (ζ := D.coordinates (D.a ^ 2))
    (D.root_orders _ D.square_order) (by norm_num)
  · change 2 * ∑ v : D.primes.places, ellVal (D.coordinates (D.a ^ 2) v - 1).val ≤ ((1 / 6 : ℝ≥0) : ℝ≥0∞)
    rw [D.cost _ D.square_order]
    exact_mod_cast (show (9 / 68 : ℝ≥0) ≤ 1 / 6 by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      norm_num)
  · exact fun i ↦ i.elim
  · intro k
    cases k
    have h_eq := (D.polynomials O).groupRingEval_eq_eval _ (D.root_orders _ D.square_order) ()
    rw [← h_eq]
    change ellVal (groupRingEval (D.ψ _ D.square_order) ((D.Y ()).element D.primes.places)) ≤
      (D.Y ()).β + ((1 / 6 : ℝ≥0) : ℝ≥0∞)
    rw [D.read, D.baseline]
    exact (D.square_read.le).trans (le_add_of_nonneg_right zero_le)

/-- The unsquared coordinate makes the system evaluate to zero. Even an arbitrarily large
finite error cannot pay its infinite valuation. -/
theorem bad (O : CoeffRing 17) (ε : ℝ≥0) :
    ¬ IsSmallTwist (D.T O) D.Y ε D.primes.places (D.ψ D.a D.order_a) := by
  intro h
  have hv := h.ellVal_value_le ()
  rw [D.read, sub_self, ellVal_zero, D.baseline] at hv
  simp at hv

/-- The changed quantified theorem applies to this singleton system even though the fixed set
omits the places above 17. The empty character choice is available for this existential. -/
theorem general_conclusion (O : CoeffRing 17) {m : ℕ} (hm : 1 ≤ m) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ (Q : Finset (FinPlace E)) (ψ : Gal(Ω/E) →* PadicAlgCl 17),
      IsAuxiliary D.S₀ Q ∧ ∀ j ∈ Set.Icc 1 m, IsSmallTwist (D.T O) D.Y ε Q (ψ ^ j) :=
  exists_anticyclotomic_twist (D.T O) D.Y (by simpa [S₀] using D.anchor.inertial) (M := 0) ⟨fun i ↦ i.elim, fun i ↦ i.elim⟩ hm hε

/-- Both inputs pay exactly this sum on every allowed choice of tame generators. -/
theorem actual_cost (O : CoeffRing 17) (c : intQpBar 17) (hc : IsPrimitiveRoot c (17 ^ 1))
    {A : FinPlace E → ClosurePlace} (hA : ∀ w, IsPlaceOver (A w) w)
    {γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w)} (hγ : ∀ w, IsTameGenerator (γ w)) :
    ∑ w ∈ D.primes.places ∪ D.primes.places.image star, ellVal (D.ψ c hc (γ w) - 1) =
      ((9 / 68 : ℝ≥0) : ℝ≥0∞) := by
  have h := (D.polynomials O).sum_ellVal_twist_tameGenerator_sub_one_eq (D.root_orders c hc) hA hγ
  exact h.trans (D.cost c hc)

/-- Even the rejected character is ramified at both places of every conjugate pair. -/
theorem marked_ramification (O : CoeffRing 17) (c : intQpBar 17) (hc : IsPrimitiveRoot c (17 ^ 1))
    (w : FinPlace E) (hw : w ∈ D.primes.places ∪ D.primes.places.image star) :
    ∃ g ∈ inertiaAbove {w}, D.ψ c hc g ≠ 1 :=
  ramified_of_finite_tame_sum (ε := 9 / 68)
    (D.actual_cost O c hc (fun v ↦ FinPlace.isPlaceOver_placeOver v)
      (fun v ↦ (FinPlace.isPlaceOver_placeOver v).isTameGenerator_tameGenerator)).le w hw

/-- The empty existential solution remains available regardless of the character-dependent
polynomial in this system. The two prescribed nonempty-support inputs test a different claim. -/
theorem trivial_choice (O : CoeffRing 17) : IsSmallTwist (D.T O) D.Y 0 ∅ 1 :=
  trivial_smallTwist_of_isEmpty _ _

end Experiment
end New.Selmer.SupportAudit.Seventeen
