import FreshSeparated
import NonemptyWindow
import CubicExistence

noncomputable section

namespace New.Selmer.DatumAudit.Cubic

open Finset NumberField
open New.Selmer.SupportAudit New.Selmer.SupportAudit.Seventeen
open scoped Classical NNReal ENNReal NNRat

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E] {O : CoeffRing 17}

/-- For the specified cubic source, a class-number test suffices to supply genuine nonempty
twist polynomials with the sharp power window. The pair may vary with the level, and both
places can avoid any prescribed finite set. -/
theorem sharp_window_of_class_number (H : Source E O)
    (hcyc : ∃ g : Gal(Ω/E), (cyclotomicCharIn O.val Ω 17 (conjGal g) : O.val) = 2)
    (hclass : ¬ 17 ∣ classNumber H.characterField) (height : ℕ) (avoid : Finset (FinPlace E)) :
    ∃ (D : Frame E O height) (X : TwistPolynomials D.T D.Y 4 (1/16) (height+1)),
      D.source = H ∧ X.auxPrimes = D.primes.places ∧
      D.primes.first ∉ avoid ∧ D.primes.second ∉ avoid ∧ X.datumPoly () = 1 ∧
      (D.T ()).β = 0 ∧
      ∀ m : ℕ, (∃ (z : X.auxPrimes → intQpBar 17)
        (hz : ∀ v, (z v : PadicAlgCl 17)^17^(height+1) = 1),
        ∀ j ∈ Set.Icc 1 m, IsSmallTwist D.T D.Y (1/6) X.auxPrimes ((X.twist (ζ := z) hz)^j)) ↔
        m < 17^height := by
  obtain ⟨B,hleft,hright,gap⟩ := H.exists_separated_pair height avoid
  obtain ⟨a,ha⟩ := exists_isPrimitiveRoot_pow (ℓ := 17) 1
  obtain ⟨y,hy⟩ : ∃ y : (𝔸f E)ˣ, artinMap Gal(Ω/E) y = B.leftData.tameGenerator :=
    artinMap_surjective Gal(Ω/E) _
  let D : Frame E O height := ⟨H,hcyc,B,a,ha,y,hy⟩
  have res : residueZero (D.T ()) D.primes.places := H.residue_zero_of_class_number hcyc gap hclass
  exact ⟨D,D.nonemptyPolynomials res,rfl,rfl,hleft,hright,rfl,H.beta_zero hcyc, D.window_iff res⟩

end New.Selmer.DatumAudit.Cubic
