import NormalizedReturn

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {A : Type*} [CommRing A]

/-- On the sextic kernel the local agreement forces the entire decomposition
group at every place above 17 to have zero additive reading. -/
theorem strict_kernel_at_seventeen (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    {P : ClosurePlace} {w : FinPlace F} (hw : IsPlaceOver P w) (hw17 : w ∈ S17)
    (g : character.ker) (hg : g ∈ decompGroup character.ker P) : μ g=1 := by
  let : TopologicalSpace (Multiplicative A) := ⊥
  let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  have lc := (IsLocallyConstant.iff_continuous μ).2 (fits_of_matches k ξ t μ m).1
  obtain ⟨x,s,hs,hx⟩ := hw.denseRange_localArtin.exists_mem_open
    (QuotientGroup.isOpenMap_coe _ (lc {μ g}).preimage_val)
    ⟨_, ⟨g,hg⟩,rfl,rfl⟩
  have equal : μ s.val=μ g := by simpa using hs
  have matched : artinMap character.ker (locIdele w x)=s.val := by
    rw [artinMap_locIdele]
    exact hw.artinAt_eq_of_localArtin_eq hx.symm
  have allowed : locIdele w x ∈ idelesUnitOff S17 := by
    simp_all [← and_forall_ne w]
  have away (u : PairPlace) : underlying u≠w := fun same ↦
    underlying_off_seventeen u (same ▸ hw17)
  exact equal.symm.trans ((m ⟨_,allowed⟩ s.val matched).trans (away_from_pair _ _ away _))

/-- At 17 the whole quadratic-base decomposition group already lies in the
sextic kernel. Every extension of the given readings therefore meets the strict condition. -/
theorem strict_at_seventeen (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (restricts : ∀ h : character.ker, z h.val=(μ h).toAdd)
    {P : ClosurePlace} {v : FinPlace E} (hv : IsPlaceOver P v) (above : v ∈ placesDividing E 17)
    (g : Gal(Ω/E)) (hg : g ∈ decompGroup Gal(Ω/E) P) : z g=0 := by
  obtain ⟨w,hw,_⟩ := hv.exists_above (L:=F)
  have hw17 : w ∈ S17 :=
    hw.valuation_natCast_lt_one_iff.1 (hv.valuation_natCast_lt_one_iff.2 above)
  let h : character.ker := ⟨g,trivial_at_seventeen hv above g hg⟩
  exact (restricts h).trans (congrArg Multiplicative.toAdd (strict_kernel_at_seventeen k ξ t μ m hw hw17 h hg))

/-- Away from the two auxiliary primes every integral local unit is invisible
to the sextic character. This kills inertia there. -/
theorem unramified_kernel_off_pair (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    {P : ClosurePlace} {w : FinPlace F} (hw : IsPlaceOver P w)
    (away : ∀ u : PairPlace, underlying u≠w)
    (g : character.ker) (hg : g ∈ inertiaGroup character.ker P) : μ g=1 := by
  obtain ⟨x,unit,artin⟩ := hw.exists_localArtin_eq_of_mem_inertiaGroup hg
  have matched : artinMap character.ker (locIdele w x)=g := by
    rw [artinMap_locIdele]
    exact hw.artinAt_eq_of_localArtin_eq artin
  exact (m ⟨_,locIdele_mem_idelesUnitOff unit⟩ g matched).trans (away_from_pair _ _ away _)

/-- Outside 5 and the two auxiliary rational primes, inertia over the quadratic
base is already in the sextic kernel and the local units there read zero. -/
theorem unramified_off_three_primes (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (restricts : ∀ h : character.ker, z h.val=(μ h).toAdd)
    {P : ClosurePlace} {v : FinPlace E} (hv : IsPlaceOver P v)
    (five : v ∉ placesDividing E 5) (first : v ∉ placesDividing E 2869771)
    (second : v ∉ placesDividing E 12622943)
    (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) P) : z g=0 := by
  obtain ⟨w,hw,_⟩ := hv.exists_above (L:=F)
  have below (p : ℕ) (divides : w ∈ placesDividing F p) : v ∈ placesDividing E p :=
    hv.valuation_natCast_lt_one_iff.1 (hw.valuation_natCast_lt_one_iff.2 divides)
  have away (u : PairPlace) : underlying u≠w := by
    rintro rfl
    rcases u with u|u
    · exact first (below _ u.property)
    · exact second (below _ u.property)
  let h : character.ker := ⟨g,unramified_away_five P (hv.valuation_natCast_eq_one_iff.2 five) g hg⟩
  exact (restricts h).trans (congrArg Multiplicative.toAdd
    (unramified_kernel_off_pair k ξ t μ m hw away h hg))

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
