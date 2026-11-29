import PairRay

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic

open NumberField Valued Polynomial
open New.Selmer.CriticalDepth.Seven
open scoped NumberField Classical

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

theorem root_equation (x : Root) : x.val^3-5*x.val-5=0 := by
  have h := (Polynomial.mem_rootSet.mp x.property).2
  simpa [form,cubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat] using h

def intRoot (x : Root) : 𝓞 F :=
  ⟨x.val,⟨form ℤ,monic ℤ,by simpa [form,cubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat] using root_equation x⟩⟩

private theorem integral_equation (x : Root) : (intRoot x)^3-5*intRoot x-5=0 := by
  apply Subtype.ext
  exact root_equation x

theorem shift_products (x : Root) :
    (intRoot x+1)*((intRoot x)^2-intRoot x-4)=1 ∧
    (intRoot x+3)*((intRoot x)^2-3*intRoot x+4)=17 := by
  constructor <;> linear_combination integral_equation x

def firstUnit (x : Root) : Fˣ :=
  Units.map (algebraMap (𝓞 F) F).toMonoidHom
    (Units.mkOfMulEqOne _ _ (shift_products x).1)

def secondUnit (x : Root) : Fˣ :=
  Units.mk0 (algebraMap (𝓞 F) F (intRoot x+3)) (by
    intro vanishes
    have zero : intRoot x+3=0 := Subtype.ext vanishes
    have h := (shift_products x).2
    rw [zero,zero_mul] at h
    norm_num at h)

private theorem factor_is_sunit (a b : 𝓞 F) (product : a*b=17) (u : Fˣ)
    (value : u.val=algebraMap (𝓞 F) F a) : principalIdele u ∈ idelesUnitOff (placesDividing F 17) := by
  apply mem_idelesUnitOff.2
  intro v away
  change (17:𝓞 F) ∉ v.asIdeal at away
  have notMem : a ∉ v.asIdeal := fun h ↦ away (product ▸ v.asIdeal.mul_mem_right b h)
  change Valued.v (algebraMap F (LocField v) u.val)=1
  rw [v_algebraMap_eq_valuation,value]
  exact (v.valuation_eq_one_iff_notMem (K:=F)).2 notMem

theorem first_at_all_places (x : Root) : principalIdele (firstUnit x) ∈ idelesUnitOff (∅ : Set (FinPlace F)) := by
  apply mem_idelesUnitOff.2
  intro v _
  change Valued.v (algebraMap F (LocField v) (algebraMap (𝓞 F) F (intRoot x+1)))=1
  rw [v_algebraMap_eq_valuation]
  apply (v.valuation_eq_one_iff_notMem (K:=F)).2
  intro h
  have one : (1:𝓞 F) ∈ v.asIdeal := (shift_products x).1 ▸ v.asIdeal.mul_mem_right _ h
  exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 one)

theorem second_at_seventeen (x : Root) : principalIdele (secondUnit x) ∈ idelesUnitOff (placesDividing F 17) :=
  factor_is_sunit _ _ (shift_products x).2 _ rfl

/-- A global character realizing the prescribed local measurements must satisfy
the two named unit rows, for every root in the very same sextic field. -/
theorem required_unit_rows {C : Type*} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (n : ℕ) (exponent : ∀ c : C, c^(17^n)=1)
    (logs : ∀ w : PairPlace, (LocField (underlying w))ˣ →* C)
    (realized : ∃! μ : character.ker →* C, Continuous μ ∧ ∀ (v : idelesUnitOff (placesDividing F 17))
      (g : character.ker), artinMap character.ker v.val=g → μ g=productReading logs v.val)
    (x : Root) : productReading logs (principalIdele (firstUnit x))=1 ∧
      productReading logs (principalIdele (secondUnit x))=1 := by
  have equations := (pair_ray_iff n exponent logs).2 realized
  exact ⟨equations _ (idelesUnitOff_mono (Set.empty_subset _) (first_at_all_places x)),
    equations _ (second_at_seventeen x)⟩

end New.Selmer.ClassTransfer.Sextic
