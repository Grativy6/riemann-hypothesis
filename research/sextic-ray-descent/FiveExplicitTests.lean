import NamedReadings137
import UnitQuotient

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace New.Selmer.ClassTransfer.Sextic.UnitTest

open Matrix Function New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField Matrix

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

private theorem killed_digit (z : Multiplicative (ZMod 17)) : z ^ 17 = 1 := by
  exact (by decide : ∀ a : Multiplicative (ZMod 17), a ^ 17 = 1) z

private def quotientReading (i : Fin 5) : UnitQuotient →* Multiplicative (ZMod 17) :=
  QuotientGroup.lift powers (globalReading i) (by
    rintro _ ⟨u,rfl⟩
    exact (map_pow (globalReading i) u 17).trans (killed_digit _))

private theorem measured_combination (i : Fin 5) (a : Fin 5 → ZMod 17) :
    (quotientReading i (combinations explicitUnits a)).toAdd = (readings *ᵥ a) i := by
  simp only [combinations,map_prod,map_pow,toAdd_prod,toAdd_pow]
  change (∑ j, (a j).val • (globalReading i (explicitUnits j)).toAdd) = _
  simp only [measurements,nsmul_eq_mul,ZMod.natCast_zmod_val,Matrix.mulVec,dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The five named units give independent classes modulo seventeenth powers. -/
theorem explicit_independent : Injective (combinations explicitUnits) := by
  intro a b eq
  have same : readings *ᵥ a = readings *ᵥ b := funext fun i ↦
    (measured_combination i a).symm.trans
      ((congrArg (fun u ↦ (quotientReading i u).toAdd) eq).trans (measured_combination i b))
  apply sub_eq_zero.mp
  apply independent
  rw [mulVec_sub,same,sub_self]

theorem explicit_five_span : Surjective (combinations explicitUnits) :=
  quotient_covered _ explicit_independent

/-- On the two original auxiliary primes, evaluate the product of all local
readings on these five root shifts. Passing the five tests is equivalent to
existence and uniqueness of the character on the original three-root kernel. -/
theorem pair_ray_iff_explicit {C : Type*} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (n : ℕ) (exponent : ∀ c : C, c ^ (17 ^ n) = 1)
    (logs : ∀ w : PairPlace, (LocField (underlying w))ˣ →* C) :
    (∀ i : Fin 5, productReading logs (principalIdele (explicitUnits i).val) = 1) ↔
    ∃! μ : character.ker →* C, Continuous μ ∧ ∀ (v : idelesUnitOff S17) (g : character.ker),
      artinMap character.ker v.val = g → μ g = productReading logs v.val := by
  rw [← pair_ray_iff n exponent logs]
  constructor
  · intro tests a h
    let f := (productReading logs).comp (principalIdele.comp GlobalUnits.subtype)
    exact test_independent_units explicitUnits explicit_independent n f
      (fun x ↦ exponent (f x)) tests ⟨a,principalIdele_mem_idelesUnitOff.1 h⟩
  · intro compatible i
    exact compatible _ (principalIdele_mem_idelesUnitOff.2 (explicitUnits i).property)


/-- If a single rotation carries each root reading to its prescribed transform,
testing one shift in each orbit suffices. Only the three forward implications
which reach another listed unit are used. -/
theorem pair_ray_iff_two_of_rotation {C : Type*} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (n : ℕ) (exponent : ∀ c : C, c ^ (17 ^ n) = 1)
    (logs : ∀ w : PairPlace, (LocField (underlying w))ˣ →* C) (A : C →* C)
    (one : ∀ j : Fin 3, productReading logs (principalIdele (shiftOne (j+1)).val) =
      A (productReading logs (principalIdele (shiftOne j).val)))
    (three : ∀ j : Fin 3, productReading logs (principalIdele (shiftThree (j+1)).val) =
      A (productReading logs (principalIdele (shiftThree j).val))) :
    (productReading logs (principalIdele (shiftOne 0).val) = 1 ∧
     productReading logs (principalIdele (shiftThree 0).val) = 1) ↔
    ∃! μ : character.ker →* C, Continuous μ ∧ ∀ (v : idelesUnitOff S17) (g : character.ker),
      artinMap character.ker v.val = g → μ g = productReading logs v.val := by
  rw [← pair_ray_iff_explicit n exponent logs]
  constructor
  · rintro ⟨hu,hv⟩
    have hu1 : productReading logs (principalIdele (shiftOne 1).val) = 1 := by
      simpa only [show (0 : Fin 3) + 1 = 1 by decide,hu,map_one] using one 0
    have hv1 : productReading logs (principalIdele (shiftThree 1).val) = 1 := by
      simpa only [show (0 : Fin 3) + 1 = 1 by decide,hv,map_one] using three 0
    have hv2 : productReading logs (principalIdele (shiftThree 2).val) = 1 := by
      simpa only [show (1 : Fin 3) + 1 = 2 by decide,hv1,map_one] using three 1
    intro i
    fin_cases i
    · exact hu
    · exact hu1
    · exact hv
    · exact hv1
    · exact hv2
  · intro h
    exact ⟨h 0,h 2⟩

end New.Selmer.ClassTransfer.Sextic.UnitTest
