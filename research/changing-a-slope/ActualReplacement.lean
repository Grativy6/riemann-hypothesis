import TwoSurvivingSlopes
import TieAtPlace

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Change

open Function NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

private def placesAt (p : Site) : Finset (FinPlace E) := (placesDividing E p.q).toFinite.toFinset

/-- Permit both rational support primes for the old ray family; impose one tie separately. -/
def allowance : Finset (FinPlace E) :=
  placesAt .first ∪ placesAt .second

def dataAt {q : ℕ} (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (f : Gal(Ω/E)) : AuxPrimeData E q :=
  ⟨P₀,(lies marked).tameGenerator,f,χ⟩

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit)

def singleAt {q : ℕ} (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (f : Gal(Ω/E)) (s : O.val) :=
  T.tiedSelmer allowance {v₀} (fun _ ↦ (dataAt χ f,fun _ : Unit ↦ s)) () ((17:O.val)^2)

theorem in_single_iff {z : Gal(Ω/E) → Level O} (mem : (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T)
    {q : ℕ} (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (f : Gal(Ω/E)) (s : O.val) :
    (fun g (_ : Unit) ↦ z g) ∈ singleAt T χ f s ↔ passes z (reduce O s) f := by
  have wide : support T ⊆ (unionWithConj T.places allowance : Set (FinPlace E)) := by
    rintro v ((hv|hv)|hv)
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ((placesDividing E Site.first.q).toFinite.mem_toFinset.2 hv)))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ ((placesDividing E Site.second.q).toFinite.mem_toFinset.2 hv)))
  have old := mem_selmerModule_of_subset mem (Set.Subset.rfl) wide
  unfold singleAt
  rw [Hearthline.SelmerTies.tied_iff, and_iff_right old]
  simp only [Finset.mem_singleton, forall_eq]
  constructor
  · exact fun h b ↦ congrFun (h b) ()
  · exact fun h b ↦ funext fun _ ↦ h b

/-- Replacing a previous slope can produce incomparable *actual tied modules*. Both directions
are witnessed by normalized global cocycles of the same named datum at the same Frobenius.
The character field of the raw auxiliary record is arbitrary because the equations do not read it. -/
theorem named_incomparable :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧ T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (17:Level O)≠0 ∧ (∃ f : Gal(Ω/E), IsFrob P₀ v₀.q f) ∧
      ∀ f : Gal(Ω/E), IsFrob P₀ v₀.q f → ∃ s t : O.val, IsUnit (reduce O t-reduce O s) ∧
        ∀ (q : ℕ) (χ : Gal(Ω/E) →* Multiplicative (ZMod q)),
          (¬singleAt T χ f s ≤ singleAt T χ f t) ∧ (¬singleAt T χ f t ≤ singleAt T χ f s) := by
  obtain ⟨O,S,γ₀,T,e,level,beta0,rho,seventeen,hasF,axes⟩ := named_axes
  refine ⟨O,S,γ₀,T,e,level,beta0,rho,seventeen,hasF,?_⟩
  intro f hf
  obtain ⟨s,t,z,w,gap,hz,hw,_,_,onlyZ,onlyW⟩ := axes f hf
  let : Nontrivial (Level O) := ⟨⟨17,0,seventeen⟩⟩
  have ne : reduce O t≠reduce O s := sub_ne_zero.1 gap.ne_zero
  refine ⟨s,t,gap,?_⟩
  intro q χ
  have zs := (in_single_iff T hz χ f s).2 ((onlyZ _).2 rfl)
  have wt := (in_single_iff T hw χ f t).2 ((onlyW _).2 rfl)
  exact ⟨fun incl ↦ ne ((onlyZ _).1 ((in_single_iff T hz χ f t).1 (incl zs))),
    fun incl ↦ ne.symm ((onlyW _).1 ((in_single_iff T hw χ f s).1 (incl wt)))⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Change
