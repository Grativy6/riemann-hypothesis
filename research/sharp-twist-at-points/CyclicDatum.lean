import New.Congruences.Selmer.OneSystem
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

noncomputable section
open New NumberField

namespace Hearthline.CyclicDatum

abbrev G := Gal(Ω/ℚ)
abbrev places := placesDividing ℚ 3469

/-- One cyclic Galois reading used for both the fixed relations and the varying twist. -/
structure Datum where
  char : G →* Multiplicative (ZMod 289)
  continuous_reading : IsLocallyConstant char
  unramified : ∀ g ∈ inertiaAbove placesᶜ, char g = 1
  mark : G
  at_mark : (char mark).toAdd = 1

local instance : Fact (Nat.Prime 3469) := ⟨by norm_num⟩

/-- The prime 3469 has 3468 = 12 · 289 units. Exponents modulo 289 give the reading. -/
theorem exists_datum : Nonempty Datum := by
  let χ := cyclotomicCharMod (Γ := G) Ω 3469
  have divides : 289 ∣ Nat.card (ZMod 3469)ˣ := by
    rw [Nat.card_eq_fintype_card,ZMod.card_units]; decide
  let e := zmodCyclicMulEquiv (inferInstance : IsCyclic (ZMod 3469)ˣ)
  let q := (ZMod.castHom divides (ZMod 289)).toAddMonoidHom.toMultiplicative.comp e.symm.toMonoidHom
  obtain ⟨k,hk⟩ := (ZMod.castHom_surjective divides) (1 : ZMod 289)
  obtain ⟨σ,hσ⟩ := cyclotomicCharMod_surjective 3469 (e (Multiplicative.ofAdd k))
  refine ⟨⟨q.comp χ, ?_, ?_, σ, ?_⟩⟩
  · let : TopologicalSpace (ZMod 3469)ˣ := ⊥
    let : DiscreteTopology (ZMod 3469)ˣ := ⟨rfl⟩
    have lc : IsLocallyConstant χ := (IsLocallyConstant.iff_continuous _).2
      (Continuous.of_isOpen_ker χ isOpen_ker_cyclotomicCharMod.out)
    exact lc.comp q
  · rintro g ⟨v,hv,A,hA,hg⟩
    have trivial : χ g = 1 := cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg
      (hA.valuation_natCast_eq_one_iff.2 hv)
    simp [trivial]
  · change (ZMod.castHom divides (ZMod 289)) (e.symm (χ σ)).toAdd = _
    rw [show χ σ = _ from hσ,e.symm_apply_apply]
    exact hk

end Hearthline.CyclicDatum
