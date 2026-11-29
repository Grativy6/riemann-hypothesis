import MarkedBlocks

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open Function NumberField New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

private def turn (l : Fin 3) : G := permEquiv.symm (assignment true l)

private theorem root_turn (l : Fin 3) : turn l (Ray.root 0)=Ray.root l := by
  change turn l (numberRoots.symm 0).val = _
  rw [Site.apply_root]
  have h : permEquiv (turn l)=assignment true l := permEquiv.apply_symm_apply _
  rw [h]
  change (numberRoots.symm (indexAt true l 0)).val=_
  simp [indexAt,Ray.root]

/-- Conjugate the old principal element so that its chosen global root is r_l. -/
def rotated (s : Site) (h l : Fin 3) : Fˣ :=
  Units.map (turn l).toMonoidHom (alpha s h)

theorem rotated_value (s : Site) (h l : Fin 3) :
    (rotated s h l).val = evaluate (coefficient s h) (Ray.root l) := by
  change turn l (alpha s h).val=_
  rw [alpha_value]
  simp only [evaluate,map_add,map_mul,map_pow,map_intCast,root_turn]

theorem rotated_embedding (s : Site) (h l : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    t.embedding (assignment b j) (rotated s h l).val =
      ((evaluate (coefficient s h) (t.liftInt (indexAt b j l)) : ℤ_[t.q]) : ℚ_[t.q]) := by
  rw [rotated_value]
  simp only [evaluate,Ray.root,map_add,map_mul,map_pow,map_intCast,Site.embedding_spec]
  rfl

theorem rotated_away (s : Site) (h l : Fin 3) (w : FinPlace F) (away : w ∉ placesDividing F s.q) :
    Valued.v (algebraMap F (LocField w) (rotated s h l).val)=1 := by
  let m := RingOfIntegers.mapRingHom (turn l).toRingHom
  obtain ⟨c,hc⟩ : ∃ c : 𝓞 F, alphaInt s h * c = s.q := ⟨_,integral_product s h⟩
  have eq : m (alphaInt s h)*m c=(s.q:𝓞 F) := by rw [←map_mul,hc,map_natCast]
  exact unit_away_of_product s (m (alphaInt s h)) (m c) eq w away

/-- The root at index l selects j=h-l on the positive side and j=h+l on the negative side. -/
def twoSlots (h l : Fin 3) : Finset Slots := {(true,h-l),(false,h+l)}

theorem mem_two (h l j : Fin 3) (b : Bool) :
    (b,j) ∈ twoSlots h l ↔ h=indexAt b j l := by
  exact (by decide : ∀ h l j : Fin 3, ∀ b : Bool, (b,j) ∈ twoSlots h l ↔ h=indexAt b j l) h l j b

theorem root_factor (s : Site) (h l : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    divisorAt s (twoSlots h l) t (b,j) = factor s h t (indexAt b j l) := by
  simp only [divisorAt,factor,mem_two]

abbrev normalized (s : Site) (h l : Fin 3) :=
  clearedBlock (rotated s h l) s (twoSlots h l)

theorem normalized_units (s : Site) (h l : Fin 3) :
    normalized s h l ∈ idelesUnitOff (∅ : Set (FinPlace F)) := by
  apply cleared_block_everywhere _ _ _ (rotated_away s h l)
  intro b j
  obtain ⟨z,eq,-⟩ := local_factor s h s (indexAt b j l)
  refine ⟨z,?_⟩
  rw [map_div₀,map_natCast,rotated_embedding,root_factor,eq,PadicInt.coe_mul,PadicInt.coe_natCast]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (factor_nonzero s h s (indexAt b j l)))

theorem local_rotated (s : Site) (h l : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    (t.entry b j (normalized s h l)).toAdd = (digits s t h (indexAt b j l) : ZMod 289) := by
  apply local_reading s h t true (indexAt b j l)
  rw [cleared_input,root_factor,rotated_embedding,alpha_at]

variable {A : Type*} [CommRing A]

private theorem rotated_digit_product (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (s : Site) (h l : Fin 3) :
    (productReading (localReadings k ξ t) (normalized s h l)).toAdd =
      globalOrbit ξ t (fun u j ↦ digits s u h j) l := by
  simp only [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,site_value,local_rotated,map_natCast]
  rfl

private theorem orbit_from_zero (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (f : Site → Fin 3 → ℕ) (l : Fin 3) :
    globalOrbit ξ t f l = weight ξ false l * globalOrbit ξ t f 0 := by
  have one : globalOrbit ξ t f 1 = ξ^2*globalOrbit ξ t f 0 := rotate_readings ξ cubic t f 0
  have two : globalOrbit ξ t f 2 = ξ^2*globalOrbit ξ t f 1 := rotate_readings ξ cubic t f 1
  have fourth : ξ^2*ξ^2=ξ := by linear_combination (ξ^2-ξ)*cubic
  fin_cases l
  · simp [weight]
  · exact one
  · change globalOrbit ξ t f (2:Fin 3)=ξ*globalOrbit ξ t f 0
    rw [two,one,←mul_assoc,fourth]

variable [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]

private theorem all_marked (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (hμ : Fits k ξ t μ) (s : Site) (h l : Fin 3) :
    singleUniformizer μ hμ.1 s true (h-l) + singleUniformizer μ hμ.1 s false (h+l) =
      -globalOrbit ξ t (fun u j ↦ digits s u h j) l := by
  have eq := block_equation k ξ t μ hμ (rotated s h l) s (twoSlots h l) (normalized_units s h l)
  rw [← rotated_digit_product k ξ t s h l]
  simpa [twoSlots,normalized] using eq

/-- The genuine nine marked pairs, with one root rotation carried through all
the previously measured local digits. -/
theorem rotated_pair_sums (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (hμ : Fits k ξ t μ)
    (s : Site) (h l : Fin 3) :
    singleUniformizer μ hμ.1 s true (h-l) + singleUniformizer μ hμ.1 s false (h+l) =
      weight ξ false l * (singleUniformizer μ hμ.1 s true h + singleUniformizer μ hμ.1 s false h) := by
  have base := all_marked k ξ t μ hμ s h 0
  simp only [sub_zero,add_zero] at base
  rw [all_marked k ξ t μ hμ s h l,orbit_from_zero ξ cubic t _ l,base,mul_neg]

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
