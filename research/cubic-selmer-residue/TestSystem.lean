import New.Congruences.Selmer.StickelbergerSystems
import Lib.General.NumberTheory.GaussValuation

noncomputable section

namespace New.Selmer.SupportAudit

open Finset MonoidAlgebra
open scoped ENNReal Classical

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ g : Gal(Ω/E)}

/-- The coefficients refer to a fixed idele at every modulus. -/
def testElement (Q : Finset (FinPlace E)) (y : (𝔸f E)ˣ) (a : intQpBar ℓ) :
    MonoidAlgebra (intQpBar ℓ) (U1ClassGroup Q) :=
  MonoidAlgebra.single (divStarClass Q y) 1 - MonoidAlgebra.single (divStarClass Q 1) a

/-- Under a character for this modulus, the group ring records its value at `g` minus `a`. -/
theorem read_testElement {Q : Finset (FinPlace E)} {y : (𝔸f E)ˣ}
    {ψ : Gal(Ω/E) →* PadicAlgCl ℓ} (hψ : IsFromU1 (placesDividing E ℓ) Q ψ)
    (hy : artinMap Gal(Ω/E) y = g) (a : intQpBar ℓ) :
    groupRingEval ψ (testElement Q y a) = ψ g - (a : PadicAlgCl ℓ) := by
  have hy' := hψ.apply_galoisLift hy
  have hone : ψ (galoisLift (1 : U1ClassGroup Q)) = 1 := by
    simpa using hψ.apply_galoisLift (g := 1) (y := 1) (by simp)
  simp [testElement, groupRingEval, Algebra.smul_def, hy', hone]

/-- A genuinely character-dependent system with an empty exponent list. The norm relation
follows because changing the modulus preserves this character value. -/
def testSystem (θ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (hc : Continuous θ) (hθ : θ g₀ ≠ 1)
    (S₀ : Finset (FinPlace E)) (g : Gal(Ω/E)) (y : (𝔸f E)ˣ) (hy : artinMap Gal(Ω/E) y = g)
    (a : intQpBar ℓ) (ha : a ≠ 1) : StickelbergerSystem ℓ S₀ g₀ where
  twistChar := θ
  continuous_twistChar := hc
  twistChar_apply_ne_one := hθ
  exponents := []
  element Q := testElement Q y a
  one_element_empty_ne_zero := by
    rw [read_testElement IsFromU1.one hy]
    exact sub_ne_zero.2 fun h ↦ ha (Subtype.ext h.symm)
  element_insert Q P _ _ ψ hψ _ _ _ _ := by
    have hmono : IsFromU1 (placesDividing E ℓ) (↑(insert P Q) : Set (FinPlace E)) ψ :=
      hψ.mono (by simp)
    rw [read_testElement hmono hy, read_testElement hψ hy, eulerFactor_nil, mul_one]

theorem beta_testSystem (θ : Gal(Ω/E) →* (PadicAlgCl ℓ)ˣ) (hc : Continuous θ) (hθ : θ g₀ ≠ 1)
    (S₀ : Finset (FinPlace E)) (g : Gal(Ω/E)) (y : (𝔸f E)ˣ) (hy : artinMap Gal(Ω/E) y = g)
    (a : intQpBar ℓ) (ha : a ≠ 1) :
    (testSystem θ hc hθ S₀ g y hy a ha).β = ellVal (1 - (a : PadicAlgCl ℓ)) := by
  change ellVal (groupRingEval (1 : Gal(Ω/E) →* PadicAlgCl ℓ) (testElement ∅ y a)) + 0 * _ = _
  rw [read_testElement IsFromU1.one hy]
  simp

end New.Selmer.SupportAudit
