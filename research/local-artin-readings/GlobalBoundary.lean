import CubicSource
import Lib.ClassField.Global.ArtinReciprocity

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open scoped NumberField
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

/-- The diagonal idele of the rational integer two is a concrete kernel element of
the global finite-idelic Artin map in this same imaginary quadratic field. -/
theorem global_symbol_loses_two :
    ∃ a : (𝔸f E)ˣ, a≠1 ∧ artinMap Gal(Ω/E) a=1 := by
  let two : Eˣ := Units.mk0 2 (by norm_num)
  refine ⟨principalIdele two,?_,artinMap_principalIdele_eq_one_of_isTotallyPositive
    (Cohomology.isTotallyPositive_of_isTotallyComplex two.val)⟩
  intro eq
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨v,-⟩ := FinPlace.exists_natCast_mem E 2
  have atPlace := congrArg (fun a : (𝔸f E)ˣ ↦ (ideleAt v a).val) eq
  change algebraMap E (LocField v) 2=1 at atPlace
  norm_num at atPlace

end New.Selmer.CriticalDepth.Seven

namespace New.Selmer.ArtinReadings

/-- On C₂ with identity involution, the nontrivial character is its own inverse.
Every norm-one difference is zero, so no character of those differences recovers it. -/
theorem no_even_descent :
    (∀ x : ZMod 2, x= -x) ∧ ¬∃ η : ZMod 2 →+ ZMod 2, ∀ x, x=η (x-x) := by
  refine ⟨by decide,?_⟩
  rintro ⟨η,h⟩
  exact (by decide : (1:ZMod 2)≠0) (by simpa using h 1)

end New.Selmer.ArtinReadings
