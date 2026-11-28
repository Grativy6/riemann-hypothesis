import New.Congruences.Selmer.TwistingTheorem
import Lib.General.NumberTheory.ImaginaryQuadraticField

noncomputable section

namespace New.Selmer.SupportAudit

open Finset
open scoped NNReal ENNReal Classical

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ Q : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {ι κ : Type} {n : ι → Type}
  [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)] {O : CoeffRing ℓ}
  {T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)} {Y : κ → StickelbergerSystem ℓ S₀ g₀}
  {ψ : Gal(Ω/E) →* PadicAlgCl ℓ}

/-- A finite budget exists for a given list exactly when none of its readings hits one.
The size of a particular prescribed budget is a further condition. -/
theorem finite_budget_iff {α : Type*} (s : Finset α) (f : α → PadicAlgCl ℓ) :
    (∃ ε : ℝ≥0, ∑ w ∈ s, ellVal (f w - 1) ≤ ε) ↔ ∀ w ∈ s, f w ≠ 1 := by
  constructor
  · rintro ⟨ε, hε⟩ w hw he
    have h := (single_le_sum (f := fun v ↦ ellVal (f v - 1)) (fun _ _ ↦ zero_le) hw).trans hε
    simp [he, ellVal_zero] at h
  · intro h
    have hfin : (∑ w ∈ s, ellVal (f w - 1)) ≠ ⊤ := ENNReal.sum_ne_top.2 fun w hw htop ↦
      (h w hw) (sub_eq_zero.1 (ellVal_eq_top_iff.1 htop))
    exact ⟨_, (ENNReal.coe_toNNReal hfin).ge⟩

/-- A single finite sum on the canonical generators already witnesses ramification at each mark.
The hypotheses on `T`, `Y` and the origin of the character play no part. -/
theorem ramified_of_finite_tame_sum {ε : ℝ≥0}
    (h : ∑ w ∈ Q ∪ Q.image star, ellVal (ψ (FinPlace.isPlaceOver_placeOver w).tameGenerator - 1) ≤ ε)
    (v : FinPlace E) (hv : v ∈ Q ∪ Q.image star) : ∃ g ∈ inertiaAbove {v}, ψ g ≠ 1 := by
  let γ (w : FinPlace E) := (FinPlace.isPlaceOver_placeOver w).tameGenerator
  have hne := (finite_budget_iff _ (fun w ↦ ψ (γ w))).1 ⟨ε, h⟩ v hv
  exact ⟨γ v, ⟨v, rfl, placeOver v, FinPlace.isPlaceOver_placeOver v, (γ v).property⟩, hne⟩

/-- Any actual Selmer datum already forces coverage of all places over the coefficient prime. -/
theorem coverage_of_datum (i : ι) (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)) :
    placesDividing E ℓ ⊆ S₀ :=
  (T i).placesDividing_subset.trans (show (↑(T i).places : Set (FinPlace E)) ⊆ ↑S₀ from (T i).subset)

/-- With no Selmer data the trivial character meets every system's bound at an empty auxiliary
set and zero error. No level, inertia witness or positivity of the error is needed. -/
theorem trivial_smallTwist_of_isEmpty [IsEmpty ι]
    (T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)) (Y : κ → StickelbergerSystem ℓ S₀ g₀) :
    IsSmallTwist T Y 0 ∅ 1 where
  isFromU1 := IsFromU1.one
  ramified v hv := by simp at hv
  length_le i := isEmptyElim i
  ellVal_value_le k := by
    simp only [StickelbergerSystem.β, ENNReal.coe_zero, add_zero]
    exact le_add_of_nonneg_right zero_le
  sum_le_of_isTameGenerator _ _ _ _ := by simp

end New.Selmer.SupportAudit
