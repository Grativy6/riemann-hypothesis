import WitnessData
import SupportFacts
import ExactLocalCost

noncomputable section

namespace New.Selmer.SupportAudit

open Finset MvPolynomial
open scoped ENNReal NNReal Classical

section General

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {ι κ : Type} {n : ι → Type}
  [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)] {O : CoeffRing ℓ}
  {T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)} {Y : κ → StickelbergerSystem ℓ S₀ g₀}

/-- With empty Selmer index, the local total and the actual system values are together
necessary and sufficient at every finite error, including zero. -/
theorem small_iff_total_and_system [IsEmpty ι] {s₀ N : ℕ} {r : ℚ≥0}
    (X : TwistPolynomials T Y s₀ r N) {z : X.auxPrimes → intQpBar ℓ}
    (hz : ∀ v, (z v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (ε : ℝ≥0) :
    IsSmallTwist T Y ε X.auxPrimes (X.twist hz) ↔
      2 * ∑ v : X.auxPrimes, ellVal (z v - 1).val ≤ ε ∧
      ∀ k, ellVal (groupRingEval (X.twist hz) ((Y k).element X.auxPrimes)) ≤ (Y k).β + ε := by
  let A (w : FinPlace E) := placeOver w
  have hA (w : FinPlace E) : IsPlaceOver (A w) w := FinPlace.isPlaceOver_placeOver w
  have hsum := X.sum_ellVal_twist_tameGenerator_sub_one_eq hz hA
    (fun w ↦ (hA w).isTameGenerator_tameGenerator)
  constructor
  · intro h
    exact ⟨hsum.symm.trans_le (h.sum_ellVal_tameGenerator_sub_one_le A hA), h.ellVal_value_le⟩
  · rintro ⟨budget, systems⟩
    exact {
      isFromU1 := X.isFromU1_twist hz
      ramified := fun w hw ↦ ramified_of_finite_tame_sum (hsum.trans_le budget) w (mem_union_left _ hw)
      length_le := fun i ↦ isEmptyElim i
      ellVal_value_le := systems
      sum_le_of_isTameGenerator := fun _ hplace _ hgen ↦
        (X.sum_ellVal_twist_tameGenerator_sub_one_eq hz hplace hgen).trans_le budget }

end General

namespace Seventeen.Experiment

open scoped New.Selmer.SupportAudit.Seventeen

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {height : ℕ} (D : Experiment E height)

lemma pair_sum (f : D.primes.places → ℝ≥0∞) :
    ∑ v, f v = f D.primes.left + f D.primes.right := by
  have hne : D.primes.left ≠ D.primes.right := fun h ↦ D.primes.distinct (congrArg Subtype.val h)
  have all : (univ : Finset D.primes.places) = {D.primes.left, D.primes.right} := by
    ext v
    constructor
    · intro _
      obtain h | h := mem_insert.1 v.property
      · have h' : v = D.primes.left := Subtype.ext h
        simp [h']
      · have h' : v = D.primes.right := Subtype.ext (mem_singleton.1 h)
        simp [h']
    · intro _
      exact mem_univ _
  rw [all, sum_insert (by simpa using hne), sum_singleton]

lemma measured (O : CoeffRing 17) (z : D.primes.places → intQpBar 17)
    (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height + 1) = 1) (ε : ℝ≥0) :
    IsSmallTwist (D.T O) D.Y ε D.primes.places ((D.polynomials O).twist (ζ := z) hz) ↔
      2 * (ellVal (z D.primes.left - 1).val + ellVal (z D.primes.right - 1).val) ≤ ε ∧
      ellVal ((z D.primes.left : PadicAlgCl 17) - (D.a : PadicAlgCl 17)) ≤ ((1 / 16 : ℝ≥0) : ℝ≥0∞) + ε := by
  refine (small_iff_total_and_system (D.polynomials O) hz ε).trans ?_
  change (2 * ∑ v : D.primes.places, ellVal (z v - 1).val ≤ ε ∧
    ∀ k, ellVal (groupRingEval (pointChar D.primes.chars _ hz) ((D.Y k).element D.primes.places)) ≤
      (D.Y k).β + ε) ↔ _
  rw [D.pair_sum]
  apply and_congr_right
  intro _
  have he := read_testElement (D.primes.fromU1 z hz) D.artin D.a
  rw [D.primes.value_at_left] at he
  constructor
  · intro h
    specialize h ()
    change ellVal (groupRingEval _ (testElement _ D.idele D.a)) ≤ (D.Y ()).β + ε at h
    rwa [he, D.baseline] at h
  · intro h k
    cases k
    change ellVal (groupRingEval _ (testElement _ D.idele D.a)) ≤ (D.Y ()).β + ε
    rwa [he, D.baseline]

end Seventeen.Experiment
end New.Selmer.SupportAudit
