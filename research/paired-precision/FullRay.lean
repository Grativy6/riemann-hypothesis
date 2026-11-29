import BadPlaces
import MatchingInertia
import AdelicGluing
import Fifty

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function Filter NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action Both
open scoped Classical NumberField Topology New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

private theorem below_divides (w : FinPlace F) (n : ℕ) :
    w.below E ∈ placesDividing E n ↔ w ∈ placesDividing F n := by
  have low : IsPlaceOver (placeOver w) (w.below E) := w.isPlaceOver_placeOver.isPlaceOver_below
  exact low.valuation_natCast_lt_one_iff.symm.trans w.isPlaceOver_placeOver.valuation_natCast_lt_one_iff

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
  (rho : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
  (marker : character T.γ=xi) {v5 : FinPlace E} (five : v5 ∈ placesDividing E 5)
  (shape : S=insert v5 (placesDividing E 17).toFinite.toFinset) (strict : ∀ w, T.Z w=⊥)
  {z : Gal(Ω/E) → Level O} (mem : (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T)

include rho marker five shape strict mem in
/-- Every cocycle in the full named untied module realizes two coordinates of the ray family.
The locally matching witness is chosen separately at each prime; global agreement then forces
the two witnesses' local parameters to obey the same principal-unit transfer. -/
theorem every_class_realizes :
    ∃ a b : Level O, Realizes (modMap O) ((reduce O).comp e) T.γ a b z := by
  let k := modMap O
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  choose t ν w fits law agrees using match_one_site T e rho marker five shape mem
  let mixed (s : Site) (b : Bool) := t s s b
  let μ := restricted T e rho mem
  let : TopologicalSpace (Multiplicative (Level O)) := ⊥
  let : DiscreteTopology (Multiplicative (Level O)) := ⟨rfl⟩
  have hc : Continuous μ := continuous_restriction T e rho mem
  refine ⟨Z mixed .first,W ξ mixed .first,mixed,μ,rfl,rfl,?_,normalized_restriction T e rho mem⟩
  apply glue_components k ξ mixed μ hc
  intro a v
  let u := ideleAt v a.val
  have supported (s : Site) (divides : v ∈ placesDividing F s.q) :
      globalRead μ hc (locIdele v u)=productReading (localReadings k ξ mixed) (locIdele v u) := by
    obtain ⟨b,j,here⟩ := position_of_divides s divides
    let p : Position := (s,b,j)
    have off : v ∉ S17 := fun h ↦ (show ¬s.q∣17 by cases s <;> decide)
      ((v.natCast_mem_iff_dvd (p:=s.q) divides).1 h)
    have unit : Valued.v u.val=1 := (mem_idelesUnitOff.1 a.property) v off
    obtain ⟨h,inert,art⟩ := unit_symbol v u unit
    have localEq := agrees s (v.below E) ((below_divides v s.q).2 divides) h.val
      ⟨v.below E,rfl,placeOver v,v.isPlaceOver_placeOver.isPlaceOver_below,inert⟩
    have read := (fits s) ⟨locIdele v u,locIdele_mem_idelesUnitOff unit⟩ h art
    rw [read_at μ hc _ h art]
    apply toAdd.injective
    change z h.val=_
    rw [localEq,(law s).2.2 h,read]
    subst v
    rw [single_value k ξ (t s) p u,single_value k ξ mixed p u]
    rfl
  by_cases first : v ∈ placesDividing F 2869771
  · exact supported .first first
  by_cases second : v ∈ placesDividing F 12622943
  · exact supported .second second
  have away (w : PairPlace) : underlying w≠v := by
    rintro rfl
    cases w with
    | inl w => exact first w.property
    | inr w => exact second w.property
  rw [away_from_pair _ v away]
  by_cases at17 : v ∈ S17
  · obtain ⟨h,loc,art⟩ := component_symbol v u
    rw [read_at μ hc _ h art]
    apply toAdd.injective
    exact strict_kernel T e rho mem strict v.isPlaceOver_placeOver.isPlaceOver_below
      ((below_divides v 17).2 at17) h loc
  · obtain ⟨h,loc,art⟩ := unit_symbol v u ((mem_idelesUnitOff.1 a.property) v at17)
    rw [read_at μ hc _ h art]
    apply toAdd.injective
    change z h.val=0
    by_cases at5 : v ∈ placesDividing F 5
    · exact kernel_at_five T e rho mem five shape v.isPlaceOver_placeOver.isPlaceOver_below
        ((below_divides v 5).2 at5) h loc
    · have bad : v.below E ∉ support T := by
        rintro ((hp|one)|two)
        · have inS := T.subset hp
          rw [shape,Finset.mem_insert] at inS
          rcases inS with eq|h17
          · exact at5 ((below_divides v 5).1 (eq ▸ five))
          · exact at17 ((below_divides v 17).1 (by simpa using h17))
        · exact first ((below_divides v 2869771).1 one)
        · exact second ((below_divides v 12622943).1 two)
      exact congrFun ((mem_selmerModule_iff.1 mem).2.1 h.val
        ⟨v.below E,bad,placeOver v,v.isPlaceOver_placeOver.isPlaceOver_below,loc⟩) ()

include rho marker five shape strict mem in
theorem complete_two_prime_cut (f : Site → Gal(Ω/E))
    (hf : ∀ s, IsFrob (closureAt (slot s)) (sitePlace (slot s)).q (f s))
    (slope : Site → Level O) (ties : ∀ s b, z (idOrConjInv b (lies (slot s)).tameGenerator)=
      slope s*z (idOrConjInv b (f s))) : z=0 := by
  obtain ⟨_,_,rep⟩ := every_class_realizes T e rho marker five shape strict mem
  exact both_prime_ties_kill_family _ _ T.γ marker rep f hf slope ties

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
