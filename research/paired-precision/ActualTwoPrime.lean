import ActualExceptions
import TieAtPlace

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function NumberField Multiplicative Module LinearMap Submodule Matrix.Module
open New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven Principal
open New.Selmer.ClassTransfer.Sextic.Ray.Action Both
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

abbrev baseSite (s : Site) := sitePlace (slot s)
def sites : Finset (FinPlace E) := {baseSite .first,baseSite .second}

theorem distinct_sites : baseSite .first≠baseSite .second := by
  intro eq
  have norms := congrArg FinPlace.q eq
  change (sitePlace (slot .first)).q=(sitePlace (slot .second)).q at norms
  rw [base_norm,base_norm] at norms
  exact (show (2869771:ℕ)≠12622943 by decide) norms

private theorem pair_of_places (s : Site) :
    placesDividing E s.q = {baseSite s,star (baseSite s)} := by
  ext v
  constructor
  · intro h
    simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using quadratic_pair (base_above (slot s)) h
  · rintro (rfl|h)
    · exact base_above (slot s)
    · obtain rfl := Set.mem_singleton_iff.1 h
      exact star_mem_placesDividing.2 (base_above (slot s))

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
  (rho : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
  (marker : character T.γ=xi) {v5 : FinPlace E} (five : v5 ∈ placesDividing E 5)
  (shape : S=insert v5 (placesDividing E 17).toFinite.toFinset) (strict : ∀ w, T.Z w=⊥)

theorem actual_allowance : (unionWithConj T.places sites : Set (FinPlace E))=support T := by
  change _=((T.places : Set (FinPlace E)) ∪ placesDividing E Site.first.q) ∪ placesDividing E Site.second.q
  rw [pair_of_places,pair_of_places]
  ext v
  simp only [unionWithConj,sites,Finset.coe_union,Finset.image_insert,Finset.image_singleton,
    Finset.coe_insert,Finset.coe_singleton,Set.mem_union,Set.mem_insert_iff,Set.mem_singleton_iff]
  tauto

def rowRecord {q : ℕ} (χ : Site → Gal(Ω/E) →* Multiplicative (ZMod q)) (f : Site → Gal(Ω/E))
    (slope : Site → O.val) (s : Site) : AuxPrimeData E q × (Unit → O.val) :=
  (⟨closureAt (slot s),(lies (slot s)).tameGenerator,f s,χ s⟩,fun _ ↦ slope s)

def recordAt {q : ℕ} (χ : Site → Gal(Ω/E) →* Multiplicative (ZMod q)) (f : Site → Gal(Ω/E))
    (slope : Site → O.val) (v : FinPlace E) : AuxPrimeData E q × (Unit → O.val) :=
  rowRecord χ f slope (if v=baseSite .first then .first else .second)

theorem at_record {q : ℕ} (χ : Site → Gal(Ω/E) →* Multiplicative (ZMod q)) (f : Site → Gal(Ω/E))
    (slope : Site → O.val) (s : Site) :
    recordAt χ f slope (baseSite s)=(⟨closureAt (slot s),(lies (slot s)).tameGenerator,f s,χ s⟩,
      fun _ ↦ slope s) := by
  apply congrArg (rowRecord χ f slope)
  cases s <;> simp [distinct_sites.symm]

include rho marker five shape strict in
/-- Imposing the two genuine local pairs on the full named allowance leaves the zero module,
at any finite slopes and any arithmetic lifts at the two fixed closure places. -/
theorem actual_two_ties_zero {q : ℕ} (χ : Site → Gal(Ω/E) →* Multiplicative (ZMod q))
    (f : Site → Gal(Ω/E)) (hf : ∀ s, IsFrob (closureAt (slot s)) (baseSite s).q (f s))
    (slope : Site → O.val) : T.tiedSelmer sites sites (recordAt χ f slope) () ((17:O.val)^2)=⊥ := by
  apply eq_bot_iff.2
  intro c hc
  obtain ⟨ambient,ties⟩ := (Hearthline.SelmerTies.tied_iff T _ _ _ _ c).1 hc
  rw [actual_allowance] at ambient
  have mem : (fun g (_ : Unit) ↦ same_class c g) ∈ ModuleAt T := (as_line c).symm ▸ ambient
  have vanish := complete_two_prime_cut T e rho marker five shape strict mem f hf
    (fun s ↦ reduce O (slope s)) (fun s b ↦ by
      have here : baseSite s ∈ sites := by cases s <;> simp [sites]
      have eq := ties (baseSite s) here b
      rw [at_record] at eq
      exact congrFun eq ())
  apply (Submodule.mem_bot O.val).2
  rw [←as_line c,vanish]
  rfl

include rho marker five shape strict in
/-- The first tilting comparison, after the second prime has already imposed its finite
slope on the same two-prime allowance, has no exception at any input, including nonunits. -/
theorem no_exception_after_second {q : ℕ} (χ : Site → Gal(Ω/E) →* Multiplicative (ZMod q))
    (f : Site → Gal(Ω/E)) (hf : ∀ s, IsFrob (closureAt (slot s)) (baseSite s).q (f s))
    (slope : Site → O.val) (u : O.val) :
    let C := T.tiedSelmer sites {baseSite .second} (recordAt χ f slope) () ((17:O.val)^2)
    let t := evalConjPair (E:=E) (O:=O.val) (n:=Unit) (B:=Level O) (lies (slot .first)).tameGenerator
    let v := evalConjPair (E:=E) (O:=O.val) (n:=Unit) (B:=Level O) (f .first)
    C ⊓ (u • t-v).ker = ⊥ := by
  apply eq_bot_iff.2
  rintro c ⟨hc,test⟩
  obtain ⟨ambient,old⟩ := (Hearthline.SelmerTies.tied_iff T _ _ _ _ c).1 hc
  rw [actual_allowance] at ambient
  have mem : (fun g (_ : Unit) ↦ same_class c g) ∈ ModuleAt T := (as_line c).symm ▸ ambient
  obtain ⟨_,_,rep⟩ := every_class_realizes T e rho marker five shape strict mem
  let lead : Site → Level O := fun s ↦ match s with | .first => reduce O u | .second => 1
  let right : Site → Level O := fun s ↦ match s with | .first => 1 | .second => reduce O (slope .second)
  have prim (s : Site) : IsCoprime (lead s) (right s) := by
    cases s
    · exact ⟨0,1,by simp [lead,right]⟩
    · exact ⟨1,0,by simp [lead,right]⟩
  have vanish := projective_ties_kill_family _ _ T.γ marker rep f hf lead right prim (by
    intro s b
    cases s
    · have eq := congrFun (LinearMap.mem_ker.1 test) (b,())
      change reduce O u * same_class c (idOrConjInv b (lies (slot .first)).tameGenerator) -
        same_class c (idOrConjInv b (f .first))=0 at eq
      simpa [lead,right] using sub_eq_zero.1 eq
    · have eq := old (baseSite .second) (Finset.mem_singleton_self _) b
      rw [at_record] at eq
      change 1*c (idOrConjInv b (lies (slot .second)).tameGenerator) ()=
        reduce O (slope .second)*c (idOrConjInv b (f .second)) ()
      rw [one_mul]
      exact congrFun eq ())
  apply (Submodule.mem_bot O.val).2
  rw [←as_line c,vanish]
  rfl

/-- Existence with a single original datum throughout: both tame coordinates identify the
whole untied module, exactly two unit residues are indispensable there at the first mark, and
imposing both local ties leaves zero. -/
theorem named_complete :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit), IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧
      (∀ s, Bijective (tameRead T s)) ∧
      length O.val (ModuleAt T)=4*IsDiscreteValuationRing.addVal O.val (17:O.val) ∧
      (∃ f : Site → Gal(Ω/E), ∀ s, IsFrob (closureAt (slot s)) (baseSite s).q (f s)) ∧
      ∀ f : Site → Gal(Ω/E), (∀ s, IsFrob (closureAt (slot s)) (baseSite s).q (f s)) →
        (∃ u v : O.valˣ, IsLocalRing.residue O (u:O.val)≠IsLocalRing.residue O (v:O.val) ∧
          exceptional T .first (f .first) u ∧ exceptional T .first (f .first) v ∧
          ∀ x : O.val, IsLocalRing.residue O x≠IsLocalRing.residue O (u:O.val) →
            IsLocalRing.residue O x≠IsLocalRing.residue O (v:O.val) → ¬exceptional T .first (f .first) x) ∧
        ∀ (q : ℕ) (χ : Site → Gal(Ω/E) →* Multiplicative (ZMod q)) (slope : Site → O.val),
          T.tiedSelmer sites sites (recordAt χ f slope) () ((17:O.val)^2)=⊥ := by
  obtain ⟨O,v,S,γ,T,e,five,_,shape,rho,ker,strict,zeta,_,beta,level⟩ := named_level_two
  have marker := datum_marker T e rho ker zeta
  refine ⟨O,S,γ,T,level,beta,tame_bijective T e rho marker five shape strict,
    full_length T e rho marker five shape strict,?_,?_⟩
  · refine ⟨fun s ↦ (matched s).val,fun s ↦ ?_⟩
    rw [show (baseSite s).q=s.q from base_norm _]
    exact (match_at s).1
  · intro f hf
    exact ⟨sharp_first T e rho marker five shape strict _ (hf .first),
      fun q χ s ↦ actual_two_ties_zero T e rho marker five shape strict χ f hf s⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
