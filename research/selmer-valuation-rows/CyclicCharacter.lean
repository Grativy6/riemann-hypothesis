import New.Congruences.Selmer.OneSystem
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic

noncomputable section
open New NumberField

namespace Hearthline.CyclicProbe

/-- A cyclic group whose order is divisible by m admits a surjection onto the additive
cyclic group of order m (written multiplicatively in the type of a group map). -/
theorem quotient_character {G : Type*} [Group G] [IsCyclic G] {m : ℕ}
    (hd : m ∣ Nat.card G) :
    ∃ q : G →* Multiplicative (ZMod m), Function.Surjective q := by
  let e := zmodCyclicMulEquiv (inferInstance : IsCyclic G)
  let r := ZMod.castHom hd (ZMod m)
  refine ⟨r.toAddMonoidHom.toMultiplicative.comp e.symm.toMonoidHom, fun y ↦ ?_⟩
  obtain ⟨b, hb⟩ := (ZMod.castHom_surjective hd) y.toAdd
  refine ⟨e (Multiplicative.ofAdd b), ?_⟩
  change Multiplicative.ofAdd (r (e.symm (e (Multiplicative.ofAdd b))).toAdd) = y
  rw [e.symm_apply_apply]
  exact congrArg Multiplicative.ofAdd hb

local instance : Fact (Nat.Prime 103) := ⟨by decide⟩

/-- An actual continuous 17-valued additive reading of the absolute Galois group of Q.
It is unramified outside 103 and reaches the residue 1. -/
theorem exists_arithmetic_reading :
    ∃ z : Gal(Ω/ℚ) → ZMod 17, IsLocallyConstant z ∧
      (∀ g h, z (g*h) = z g + z h) ∧
      (∀ g ∈ inertiaAbove (placesDividing ℚ 103)ᶜ, z g = 0) ∧ ∃ g, z g = 1 := by
  let χ := cyclotomicCharMod (Γ := Gal(Ω/ℚ)) Ω 103
  have hd : 17 ∣ Nat.card (ZMod 103)ˣ := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units]; decide
  obtain ⟨q, hq⟩ := quotient_character hd
  let z (g : Gal(Ω/ℚ)) := (q (χ g)).toAdd
  refine ⟨z, ?_, fun g h ↦ ?_, ?_, ?_⟩
  · let : TopologicalSpace ((ZMod 103)ˣ) := ⊥
    let : DiscreteTopology ((ZMod 103)ˣ) := ⟨rfl⟩
    have hl : IsLocallyConstant χ := (IsLocallyConstant.iff_continuous _).2
      (Continuous.of_isOpen_ker χ isOpen_ker_cyclotomicCharMod.out)
    exact hl.comp fun u ↦ (q u).toAdd
  · simp [z, map_mul]
  · rintro g ⟨v, hv, A, hA, hg⟩
    have hu : A.valuation (103 : Ω) = 1 :=
      hA.valuation_natCast_eq_one_iff.2 hv
    have hχ : χ g = 1 := cyclotomicCharMod_eq_one_of_mem_inertiaGroup hg hu
    simp [z, hχ]
  · obtain ⟨u, hu⟩ := hq (Multiplicative.ofAdd (1 : ZMod 17))
    obtain ⟨g, hg⟩ := cyclotomicCharMod_surjective 103 u
    exact ⟨g, show (q (χ g)).toAdd = 1 by rw [show χ g = u from hg, hu]; rfl⟩

end Hearthline.CyclicProbe
