import TwoGlobalUnits
import TauCeti.NumberTheory.NumberField.Units.SUnit.FundamentalSystem

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic

open NumberField Module Function
open New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private local instance : IsTotallyComplex F := isTotallyComplex_of_algebra E F
private local instance : Fact character.ker.IsOpen := ⟨(locally_constant.isClopen_fiber 1).2⟩

abbrev S17 := placesDividing F 17
abbrev GlobalUnits := S17.unit F

theorem unique_seventeen {v w : FinPlace E} (v17 : v ∈ placesDividing E 17)
    (w17 : w ∈ placesDividing E 17) : v=w := by
  have chi : chiK 7 (17:ℕ) = -1 := by rw [chiK_eq_legendreSym];norm_num
  have order : v.q≠17 := fun eq ↦ ((QuadField.q_eq_iff_chiK_ne_neg_one v v17).1 eq) chi
  obtain ⟨u,places,types⟩ := QuadField.prime_inert_or_eq_mul v v17
  rcases types with ⟨rfl,-⟩ | ⟨bad,-⟩
  · exact ((places w).1 w17).elim Eq.symm Eq.symm
  · exact (order bad).elim

theorem below_place_iff (w : FinPlace F) (p : ℕ) :
    w ∈ placesDividing F p ↔ w.below E ∈ placesDividing E p :=
  w.isPlaceOver_placeOver.valuation_natCast_lt_one_iff.symm.trans
    (w.isPlaceOver_placeOver.isPlaceOver_below (K:=E)).valuation_natCast_lt_one_iff

/-- The single base place above seventeen splits in the cubic extension. -/
theorem three_places : S17.ncard=3 := by
  obtain ⟨v,hv⟩ := FinPlace.exists_natCast_mem E 17
  have decomp : decompGroup Gal(Ω/E) (placeOver v) ≤ character.ker :=
    fun g hg ↦ trivial_at_seventeen v.isPlaceOver_placeOver hv g hg
  have count := v.isPlaceOver_placeOver.ncard_above_mul_relIndex_eq_finrank (L:=F) character.ker
  rw [Subgroup.relIndex_eq_one.mpr decomp,mul_one,degree_over_quadratic] at count
  have places : S17 = {w : FinPlace F | w.below E=v} := by
    ext w
    change w ∈ placesDividing F 17 ↔ w.below E=v
    rw [below_place_iff]
    exact ⟨fun h ↦ unique_seventeen h hv,fun eq ↦ eq.symm ▸ hv⟩
  rwa [places]

theorem five_generators : NumberField.Units.rank F + Nat.card S17=5 := by
  have arch := InfinitePlace.card_add_two_mul_card_eq_rank F
  rw [IsTotallyComplex.nrRealPlaces_eq_zero,degree_over_rational] at arch
  rw [NumberField.Units.rank,InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero,Nat.card_coe_set_eq,three_places]
  omega

private theorem no_root_seventeen (z : F) (h : z^17=1) : z=1 := by
  by_contra ne
  have ord : orderOf z = 17 := ((Nat.dvd_prime (by decide : Nat.Prime 17)).1
    (orderOf_dvd_of_pow_eq_one h)).resolve_left (fun eq ↦ ne (orderOf_eq_one_iff.1 eq))
  have primitive := IsPrimitiveRoot.iff_orderOf.2 ord
  have poly := primitive.minpoly_eq_cyclotomic_of_irreducible
    (Polynomial.cyclotomic.irreducible_rat (show 0<17 by decide))
  have size := minpoly.natDegree_le (A:=ℚ) (B:=F) z
  rw [← poly,Polynomial.natDegree_cyclotomic,degree_over_rational] at size
  exact (by decide : ¬ Nat.totient 17 ≤ 6) size

/-- No finite-order S-unit has order divisible by 17 in a sextic number field:
a primitive seventeenth root would have rational degree sixteen. -/
theorem torsion_unit_order (u : CommGroup.torsion GlobalUnits) : ¬17 ∣ orderOf u.val := by
  intro div
  let d := orderOf u.val
  have pos : 0<d := orderOf_pos_iff.2 u.property
  have power : (u.val^(d/17))^17=1 := by rw [←pow_mul,Nat.div_mul_cancel div,pow_orderOf_eq_one]
  have fieldPower : (((u.val^(d/17)).val : Fˣ):F)^17=1 :=
    congrArg (fun a : GlobalUnits ↦ (a.val:F)) power
  have one : u.val^(d/17)=1 := Subtype.ext (Units.ext (no_root_seventeen _ fieldPower))
  have le := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd pos div) (by decide)) (orderOf_dvd_of_pow_eq_one one)
  exact (Nat.div_lt_self pos (by decide : 1<17)).not_ge le

/-- Five units suffice for the full diagonal compatibility test for arbitrary
17-primary local readings, without any cubic equivariance assumption. -/
def fundamental (i : Fin 5) : GlobalUnits :=
  TauCeti.NumberField.SUnit.fundSystem S17 ((finCongr five_generators).symm i)

theorem test_five {C : Type*} [CommGroup C] (n : ℕ) (exponent : ∀ c : C, c^(17^n)=1)
    (f : GlobalUnits →* C) (test : ∀ i, f (fundamental i)=1) : ∀ a, f a=1 := by
  intro a
  obtain ⟨⟨u,e⟩,eq,-⟩ := TauCeti.NumberField.SUnit.exist_unique_eq_mul_prod S17 a
  have tors : f u.val=1 := by
    have kill : (f u.val)^(orderOf u.val)=1 := by rw [←map_pow,pow_orderOf_eq_one,map_one]
    have cop := ((by decide : Nat.Prime 17).coprime_iff_not_dvd.2 (torsion_unit_order u)).symm.pow_right n
    apply orderOf_eq_one_iff.1
    exact Nat.dvd_one.1 (cop.gcd_eq_one ▸ Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one kill)
      (orderOf_dvd_of_pow_eq_one (exponent _)))
  have gen (i) : f (TauCeti.NumberField.SUnit.fundSystem S17 i)=1 := by
    let e := finCongr five_generators
    have h := test (e i)
    change f (TauCeti.NumberField.SUnit.fundSystem S17 (e.symm (e i))) = 1 at h
    rwa [e.symm_apply_apply] at h
  rw [eq,map_mul,map_prod,tors,one_mul]
  exact Finset.prod_eq_one fun i _ ↦ by rw [map_zpow,gen,one_zpow]

theorem pair_ray_iff_five {C : Type*} [CommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    (n : ℕ) (exponent : ∀ c : C, c^(17^n)=1) (logs : ∀ w : PairPlace, (LocField (underlying w))ˣ →* C) :
    (∀ i : Fin 5, productReading logs (principalIdele (fundamental i).val)=1) ↔
    ∃! μ : character.ker →* C, Continuous μ ∧ ∀ (v : idelesUnitOff S17) (g : character.ker),
      artinMap character.ker v.val=g → μ g=productReading logs v.val := by
  rw [←pair_ray_iff n exponent logs]
  constructor
  · intro tests a ha
    let f := (productReading logs).comp (principalIdele.comp GlobalUnits.subtype)
    exact test_five n exponent f tests ⟨a,principalIdele_mem_idelesUnitOff.1 ha⟩
  · intro tests i
    exact tests _ (principalIdele_mem_idelesUnitOff.2 (fundamental i).property)

end New.Selmer.ClassTransfer.Sextic
