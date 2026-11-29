import QuadraticUnits

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

abbrev quadraticCleared (s : Site) := clearedBlock (baseGenerator s) s positiveSlots

theorem quadratic_cleared_units (s : Site) :
    quadraticCleared s ∈ idelesUnitOff (∅ : Set (FinPlace F)) :=
  cleared_block_everywhere _ _ _ (base_away s) (base_units s)

/-- Both the quadratic principal element and its clearing factor are constant as j
runs around one orbit. Its actual local logarithm is consequently constant there. -/
theorem quadratic_entry_constant (s t : Site) (b : Bool) (j : Fin 3) :
    t.entry b j (quadraticCleared s)=t.entry b 0 (quadraticCleared s) := by
  apply congrArg t.localLog
  apply Units.ext
  rw [cleared_input,cleared_input,base_embedding,base_embedding,positive_factor,positive_factor]

variable {A : Type*} [CommRing A]

private theorem quadratic_site (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (s t : Site) (a b : A) : (siteReading k ξ t a b (quadraticCleared s)).toAdd=0 := by
  let x := k (t.entry true 0 (quadraticCleared s)).toAdd
  let y := k (t.entry false 0 (quadraticCleared s)).toAdd
  calc _ = ∑ j : Fin 3, (weight ξ true j*a*x + weight ξ false j*b*y) := by
             rw [site_value]
             apply Finset.sum_congr rfl
             intro j _
             rw [quadratic_entry_constant s t true j,quadratic_entry_constant s t false j]
       _ = 0 := by
             simp [weight,Fin.sum_univ_three]
             linear_combination (a*x+b*y)*cubic

variable [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]

/-- The quadratic prime generator gives a separate global product relation on
the positive orbit. It marks its three places and the local weights sum to zero
on each constant residue orbit. -/
theorem positive_orbit_sum (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (hμ : Fits k ξ t μ) (s : Site) :
    ∑ j : Fin 3, singleUniformizer μ hμ.1 s true j = 0 := by
  have localZero : (productReading (localReadings k ξ t) (quadraticCleared s)).toAdd = 0 := by
    rw [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,quadratic_site k ξ cubic,quadratic_site k ξ cubic,add_zero]
  have h := block_equation k ξ t μ hμ (baseGenerator s) s positiveSlots (quadratic_cleared_units s)
  change _ = -(productReading (localReadings k ξ t) (quadraticCleared s)).toAdd at h
  rw [localZero,neg_zero] at h
  have list : positiveSlots = {(true,0),(true,1),(true,2)} := by decide
  simpa [list,Fin.sum_univ_three,add_assoc] using h

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
