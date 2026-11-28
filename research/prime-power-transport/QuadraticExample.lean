import QuadraticTwist
import Lib.General.NumberTheory.ImaginaryQuadraticField

noncomputable section

namespace New.Selmer.PowerTransport.Seven

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where
  mod_eight := by decide
private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private local instance : ThePrime 17 := ⟨⟩

private abbrev E := QuadField 7
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra
private def O : CoeffRing 17 := ⟨_, ⟨(⊥ : FiniteGaloisIntermediateField ℚ_[17] (PadicAlgCl 17)), rfl⟩⟩
private def S₀ := (placesDividing E 17).toFinite.toFinset
private def T (i : Empty) : SelmerDatum 17 S₀ (1 : Gal(Ω/E)) O.val Unit := i.elim
private def Y (i : Empty) : StickelbergerSystem 17 S₀ (1 : Gal(Ω/E)) := i.elim

/-- A nonempty zero-cost example in the specified field, at the prime 17 and with
the base 17-adic coefficient ring. The two polynomial-test families are empty. -/
theorem exists_quadratic_zero_cost :
    ∃ (P : FinPlace E) (ψ : Gal(Ω/E) →* PadicAlgCl 17),
      star P ≠ P ∧ ψ ^ 2 = 1 ∧ IsSmallTwist T Y 0 {P} ψ :=
  exists_zero_cost_nonempty (by decide : 17 ≠ 2) T Y

end New.Selmer.PowerTransport.Seven
