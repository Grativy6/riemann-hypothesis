import Evaluation137
import PadicReading137

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.UnitTest

open Function New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 137) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

private def assignment (i : Fin 5) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (orderings i) ((by decide : ∀ j, Bijective (orderings j)) i)

private def embedding (i : Fin 5) : F →ₐ[ℚ] ℚ_[137] := (realise (assignment i)).choose

private theorem coordinates (i : Fin 5) (j : Fin 3) :
    embedding i (numberRoots.symm j).val = liftRat (orderings i j) :=
  (realise (assignment i)).choose_spec j

def shiftOne (i : Fin 3) : GlobalUnits :=
  ⟨firstUnit (numberRoots.symm i), principalIdele_mem_idelesUnitOff.1
    (idelesUnitOff_mono (Set.empty_subset S17) (first_at_all_places _))⟩

def shiftThree (i : Fin 3) : GlobalUnits :=
  ⟨secondUnit (numberRoots.symm i), principalIdele_mem_idelesUnitOff.1 (second_at_seventeen _)⟩

/-- Two ordinary root-shift units and three units allowing denominators at 17. -/
def explicitUnits : Fin 5 → GlobalUnits :=
  ![shiftOne 0, shiftOne 1, shiftThree 0, shiftThree 1, shiftThree 2]

/-- Apply the chosen rational embedding to the global unit and read its eighth power in the group of seventeenth roots of unity. -/
def globalReading (i : Fin 5) : GlobalUnits →* Multiplicative (ZMod 17) :=
  powerReading.comp ((Units.map (embedding i).toMonoidHom).comp GlobalUnits.subtype)

private def inputs (i : Fin 5) : Fin 5 → ℤ_[137] :=
  let v := fun j ↦ liftInt (orderings i j)
  ![v 0 + 1, v 1 + 1, v 0 + 3, v 1 + 3, v 2 + 3]

private theorem eval_one (i : Fin 5) (j : Fin 3) :
    embedding i ((shiftOne j).val.val) = (liftInt (orderings i j) + 1 : ℤ_[137]) := by
  change embedding i ((numberRoots.symm j).val + 1) = _
  rw [map_add, map_one, coordinates]
  rfl

private theorem eval_three (i : Fin 5) (j : Fin 3) :
    embedding i ((shiftThree j).val.val) = (liftInt (orderings i j) + 3 : ℤ_[137]) := by
  change embedding i ((numberRoots.symm j).val + 3) = _
  rw [map_add, map_ofNat, coordinates]
  rfl

private theorem eval_inputs (i j : Fin 5) :
    embedding i ((explicitUnits j).val.val) = inputs i j := by
  fin_cases j
  · exact eval_one i 0
  · exact eval_one i 1
  · exact eval_three i 0
  · exact eval_three i 1
  · exact eval_three i 2

private theorem residue_inputs (i j : Fin 5) :
    PadicInt.toZMod (inputs i j) = valuesAt (residues ∘ orderings i) j := by
  fin_cases j <;> simp [inputs, valuesAt, reduction_lift, map_ofNat]

/-- Each entry of the finite table is the character value of the actual named S-unit. -/
theorem measurements (i j : Fin 5) :
    (globalReading i (explicitUnits j)).toAdd = readings i j := by
  apply powerReading_of_unit _ (inputs i j) (eval_inputs i j)
  · rw [residue_inputs]
    exact (by decide : ∀ a b, valuesAt (residues ∘ orderings a) b ≠ 0) i j
  · rw [residue_inputs]
    exact readings_at_roots i j


/-- Combine the five actual readings with one row of the inverse matrix. -/
def omissionWitness (j : Fin 5) : GlobalUnits →* Multiplicative (ZMod 17) :=
  ∏ i, (globalReading i) ^ (inverseTable j i).val

/-- Dropping any listed unit leaves a global unit character which the other four
cannot see. Its additive reading is one on that unit and zero on all the others. -/
theorem omission_value (j k : Fin 5) :
    (omissionWitness j (explicitUnits k)).toAdd = if j=k then 1 else 0 := by
  simp only [omissionWitness,MonoidHom.finsetProd_apply,MonoidHom.pow_apply,
    toAdd_prod,toAdd_pow,measurements,nsmul_eq_mul,ZMod.natCast_zmod_val]
  change (inverseTable * readings) j k = _
  rw [left_inverse,Matrix.one_apply]

end New.Selmer.ClassTransfer.Sextic.UnitTest
