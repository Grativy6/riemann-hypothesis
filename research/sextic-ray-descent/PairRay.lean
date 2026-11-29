import NamedRayCriterion

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic

open Function Subgroup NumberField Valued
open scoped NumberField Classical
open New.Selmer.CriticalDepth.Seven

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 2869771) := ⟨by norm_num⟩
private local instance : Fact (Nat.Prime 12622943) := ⟨by norm_num⟩

/-- The actual finite places of the splitting field over the two original rational norms. -/
abbrev PairPlace := (placesDividing F 2869771) ⊕ (placesDividing F 12622943)

def underlying : PairPlace → FinPlace F := Sum.elim Subtype.val Subtype.val

theorem underlying_injective : Injective underlying := by
  rintro (a|a) (b|b) eq
  · exact congrArg Sum.inl (Subtype.ext eq)
  · exfalso
    change a.val=b.val at eq
    have atBoth : (12622943:𝓞 F) ∈ a.val.asIdeal := eq.symm ▸ b.property
    exact (by decide : ¬2869771∣12622943) ((a.val.natCast_mem_iff_dvd a.property).1 atBoth)
  · exfalso
    change a.val=b.val at eq
    have atBoth : (12622943:𝓞 F) ∈ b.val.asIdeal := eq ▸ a.property
    exact (by decide : ¬2869771∣12622943) ((b.val.natCast_mem_iff_dvd b.property).1 atBoth)
  · exact congrArg Sum.inr (Subtype.ext eq)

theorem underlying_off_seventeen (w : PairPlace) : underlying w ∉ placesDividing F 17 := by
  rcases w with v|v
  · exact fun h ↦ (by decide : ¬2869771∣17) ((v.val.natCast_mem_iff_dvd v.property).1 h)
  · exact fun h ↦ (by decide : ¬12622943∣17) ((v.val.natCast_mem_iff_dvd v.property).1 h)

variable {C : Type*} [CommGroup C]

def productReading (logs : ∀ w : PairPlace, (LocField (underlying w))ˣ →* C) :
    (𝔸f F)ˣ →* C :=
  ∏ w, (logs w).comp (ideleAt (underlying w))

theorem at_one_place (logs : ∀ w : PairPlace, (LocField (underlying w))ˣ →* C)
    (v : PairPlace) (u : (LocField (underlying v))ˣ) :
    productReading logs (locIdele (underlying v) u)=logs v u := by
  simp only [productReading,MonoidHom.finsetProd_apply,MonoidHom.comp_apply]
  rw [Finset.prod_eq_single v]
  · simp
  · intro b _ h
    rw [ideleAt_locIdele_of_ne (underlying_injective.ne h),map_one]
  · simp

theorem away_from_pair (logs : ∀ w : PairPlace, (LocField (underlying w))ˣ →* C)
    (v : FinPlace F) (away : ∀ w, underlying w≠v) (u : (LocField v)ˣ) :
    productReading logs (locIdele v u)=1 := by
  simp [productReading,MonoidHom.finsetProd_apply,ideleAt_locIdele_of_ne,away]

/-- The actual two-prime product of local readings over the strict set above 17
extends to the three-root Galois kernel if and only if the product on every global
17-unit is one. This statement proves existence and uniqueness together. -/
theorem pair_ray_iff [TopologicalSpace C] [DiscreteTopology C] (n : ℕ) (exponent : ∀ c : C, c^(17^n)=1)
    (logs : ∀ w : PairPlace, (LocField (underlying w))ˣ →* C) :
    (∀ a : Fˣ, principalIdele a ∈ idelesUnitOff (placesDividing F 17) →
      productReading logs (principalIdele a)=1) ↔
    ∃! μ : character.ker →* C, Continuous μ ∧ ∀ (v : idelesUnitOff (placesDividing F 17))
      (g : character.ker), artinMap character.ker v.val=g → μ g=productReading logs v.val := by
  let V := idelesUnitOff (placesDividing F 17)
  let f := (productReading logs).comp V.subtype
  have each (w : PairPlace) : Continuous (logs w) := by
    apply Continuous.of_isOpen_ker
    apply isOpen_of_forall_pow_mem (pow_ne_zero n (by decide : (17:ℕ)≠0))
    intro y
    change logs w (y^(17^n))=1
    rw [map_pow,exponent]
  have cont : Continuous f := by
    change Continuous (fun v : V ↦ productReading logs v.val)
    simp only [productReading,MonoidHom.finsetProd_apply,MonoidHom.comp_apply]
    fun_prop
  exact ray_character_iff n exponent _ f ((IsLocallyConstant.iff_continuous _).2 cont)

end New.Selmer.ClassTransfer.Sextic
