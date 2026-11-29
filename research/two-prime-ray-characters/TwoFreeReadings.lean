import PrimeProbes

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray

open NumberField Function Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : IsTotallyComplex F := isTotallyComplex_of_algebra E F
variable {A : Type*} [CommRing A] [TopologicalSpace (Multiplicative A)]

def Fits (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) :=
  Continuous μ ∧ ∀ (v : idelesUnitOff S17) (g : character.ker), artinMap character.ker v.val=g →
    μ g=productReading (localReadings k ξ t) v.val

private theorem transfer_of_fits (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) {μ : character.ker →* Multiplicative A} (h : Fits k ξ t μ) :
    Z t .second=257*Z t .first+51*W ξ t .first ∧ W ξ t .second=95*Z t .first+254*W ξ t .first := by
  -- Necessity only uses the two principal ideles, so existence by itself suffices.
  have compatible (a : GlobalUnits) : productReading (localReadings k ξ t) (principalIdele a.val)=1 := by
    have ha := principalIdele_mem_idelesUnitOff.2 a.property
    have pr : artinMap character.ker (principalIdele a.val)=1 :=
      artinMap_principalIdele_eq_one_of_isTotallyPositive (Cohomology.isTotallyPositive_of_isTotallyComplex a.val.val)
    exact (h.2 ⟨_,ha⟩ 1 (by simpa using pr)).symm.trans (map_one μ)
  apply (New.Selmer.LengthAudit.CrossReadings.full_unit_equations
    (show (289:A)=0 by simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)) _ _ _ _).1
  constructor
  · rw [← unit_equation k ξ cubic,← unit_product k]
    exact congrArg Multiplicative.toAdd (compatible (UnitTest.shiftOne 0))
  · rw [← prime_equation k ξ cubic,← prime_product k]
    exact congrArg Multiplicative.toAdd (compatible (UnitTest.shiftThree 0))

omit [TopologicalSpace (Multiplicative A)] in
private theorem same_coordinates (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    {t u : Site → Bool → A} (eq : ∀ s, Z t s=Z u s ∧ W ξ t s=W ξ u s) : t=u := by
  funext s b
  have h : (t s true,t s false)=(u s true,u s false) := (coordinates_bijective k ξ cubic).1
    (show (t s true+t s false,ξ*t s true+ξ^2*t s false) =
      (u s true+u s false,ξ*u s true+ξ^2*u s false) from Prod.ext (eq s).1 (eq s).2)
  cases b
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

/-- Every pair of first-prime coordinates gives exactly one set of the four
local coefficients and one global character realizing those local readings. -/
theorem two_free [DiscreteTopology (Multiplicative A)] (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (z w : A) :
    ∃! d : (Site → Bool → A) × (character.ker →* Multiplicative A),
      Z d.1 .first=z ∧ W ξ d.1 .first=w ∧ Fits k ξ d.1 d.2 := by
  obtain ⟨⟨a,b⟩,h1⟩ := (coordinates_bijective k ξ cubic).2 (z,w)
  obtain ⟨⟨c,f⟩,h2⟩ := (coordinates_bijective k ξ cubic).2 (257*z+51*w,95*z+254*w)
  let t : Site → Bool → A
    | .first,true => a | .first,false => b
    | .second,true => c | .second,false => f
  have tz : Z t .first=z := congrArg Prod.fst h1
  have tw : W ξ t .first=w := congrArg Prod.snd h1
  have tz' : Z t .second=257*z+51*w := congrArg Prod.fst h2
  have tw' : W ξ t .second=95*z+254*w := congrArg Prod.snd h2
  have graph : Z t .second=257*Z t .first+51*W ξ t .first ∧ W ξ t .second=95*Z t .first+254*W ξ t .first := by
    rw [tz,tw]
    exact ⟨tz',tw'⟩
  obtain ⟨μ,law,unique⟩ := (ray_iff_transfer k ξ cubic t).2 graph
  refine ⟨⟨t,μ⟩,⟨tz,tw,law⟩,?_⟩
  rintro ⟨u,ν⟩ ⟨uz,uw,hν⟩
  have ug := transfer_of_fits k ξ cubic u hν
  have same : u=t := same_coordinates k ξ cubic (by
    intro site
    cases site with
    | first => exact ⟨uz.trans tz.symm,uw.trans tw.symm⟩
    | second =>
      rw [ug.1,ug.2,uz,uw,tz',tw']
      exact ⟨rfl,rfl⟩)
  subst u
  exact Prod.ext rfl (unique ν hν)

/-- Two different first-prime pairs cannot give the same character. -/
theorem separates_first (k : ZMod 289 →+* A) (ξ : A) {t u : Site → Bool → A}
    (μ : character.ker →* Multiplicative A) (a : Fits k ξ t μ) (b : Fits k ξ u μ) :
    (Z t .first,W ξ t .first)=(Z u .first,W ξ u .first) := by
  rw [recovered_parameters k ξ t u μ a.2 b.2]

end New.Selmer.ClassTransfer.Sextic.Ray
