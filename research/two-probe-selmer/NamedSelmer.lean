import Precision

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

/-- Local constancy follows from agreement on the actual ideles and the formula
for the normalized return. -/
theorem realizes_locallyConstant {A : Type*} [CommRing A] (k : ZMod 289 →+* A)
    (r : SourceRing →+* A) (γ : Gal(Ω/E)) (marker : character γ=xi)
    {a b : A} {z : Gal(Ω/E) → A} (rep : Realizes k r γ a b z) : IsLocallyConstant z := by
  obtain ⟨t,μ,_,_,m,zlaw⟩ := rep
  let u := 193*(2+r xi)
  have c : (r xi)^2+r xi+1=0 := by simpa using congrArg r xi_poly
  have inv : u*(1-r (character γ))=1 := by rw [marker];exact NormalizedReturn.cubic_inverse k _ c
  rw [NormalizedReturn.extension_unique character r.toMonoidHom γ u inv μ z zlaw.1 zlaw.2.1 zlaw.2.2]
  exact NormalizedReturn.locallyConstant_of_matches k _ t μ m γ u

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}

def support (T : SelmerDatum 17 S γ₀ O.val Unit) : Set (FinPlace E) :=
  ((T.places : Set (FinPlace E)) ∪ placesDividing E 2869771) ∪ placesDividing E 12622943

/-- The ambient datum parameter γ₀ and the normalizing field T.γ are separate
arguments in the community definition. Its specified scalar and the faithful
cubic kernel identify the character value on the normalizer actually used. -/
theorem datum_marker (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
    (ρ : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
    (ker : ∀ g, e (character g)=1 ↔ ∀ r : Roots, g r.val=r.val)
    (ζ : T.ζ=e xi) : character T.γ=xi := by
  obtain ⟨h,hh⟩ := takes_xi
  have val := congrArg (fun M : Matrix Unit Unit O.val ↦ M () ()) T.ρ_γ
  have eq : e (character T.γ)=e (character h) := by
    simpa [ρ,DatumAudit.lineRep_scalar,ζ,hh] using val
  have one : e (character (T.γ/h))=1 := by
    rw [div_eq_mul_inv,map_mul,map_mul,eq,←map_mul,←map_mul,mul_inv_cancel,map_one,map_one]
  have same := (kernel_iff_fixes_roots _).2 ((ker _).1 one)
  calc character T.γ = character ((T.γ/h)*h) := by rw [div_mul_cancel]
       _ = xi := by rw [map_mul,same,one_mul,hh]

theorem places_over_five (T : SelmerDatum 17 S γ₀ O.val Unit) (v : FinPlace E)
    (above : v ∈ placesDividing E 5) (places : S=insert v (placesDividing E 17).toFinite.toFinset) :
    placesDividing E 5 ⊆ (T.places : Set (FinPlace E)) := by
  obtain ⟨w,hw,_,_,_⟩ := T.γ_mem_inertiaAbove
  have hs := T.subset hw.1
  rw [places,Finset.mem_insert] at hs
  have eq : w=v := hs.resolve_right (fun m ↦ hw.2 (by simpa using m))
  intro x hx
  rw [unique_five hx above,←eq]
  exact hw.1

/-- Membership in the maintained Selmer module at precision 17², before the
auxiliary tie equations. The local conditions use T.classRelations itself. -/
theorem mem_named_module (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
    (ρ : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
    (marker : character T.γ=xi) (five : placesDividing E 5 ⊆ (T.places : Set (FinPlace E)))
    {a b : Level O} {z : Gal(Ω/E) → Level O}
    (rep : Realizes (modMap O) ((reduce O).comp e) T.γ a b z) :
    (fun g (_ : Unit) ↦ z g) ∈ selmerModule T.ρ (support T) T.classRelations (Level O) := by
  have lc := realizes_locallyConstant (modMap O) _ T.γ marker rep
  obtain ⟨t,μ,_,_,m,zlaw⟩ := rep
  apply mem_selmerModule_iff.2
  refine ⟨?_,?_,?_,lc.comp (fun x (_ : Unit) ↦ x)⟩
  · intro g h
    rw [ρ,DatumAudit.lineRep_scalar,smul_assoc,one_smul]
    funext i
    exact zlaw.1 g h
  · rintro g ⟨v,outside,P,hP,inertia⟩
    funext i
    exact unramified_off_three_primes _ _ t μ m z zlaw.2.2 hP
      (fun hv ↦ outside (Or.inl (Or.inl (five hv))))
      (fun hv ↦ outside (Or.inl (Or.inr hv))) (fun hv ↦ outside (Or.inr hv)) g inertia
  · have localCondition : (fun g (_ : Unit) ↦ z g) ∈ obeying T.localRelations (Level O) := by
      apply T.mem_obeying_localRelations_iff.2
      intro w
      have dead : (fun g : decompGroup Gal(Ω/E) (placeOver w.val) ↦ fun _ : Unit ↦ z g.val)=0 :=
        funext fun g ↦ funext fun _ ↦ strict_at_seventeen _ _ t μ m z zlaw.2.2
          w.val.isPlaceOver_placeOver w.property g.val g.property
      rw [dead]
      exact Submodule.zero_mem _
    apply mem_obeying.2
    rintro f (old|marked)
    · exact mem_obeying.1 localCondition f old
    · obtain rfl := Set.mem_singleton_iff.1 marked
      simp [zlaw.2.1]
      rfl

/-- Produce the two-coordinate family for an actual level-two datum of the
original cubic, with its own internal normalizing element. -/
theorem named_family :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧
      T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧ character T.γ=xi ∧
      ∀ a b : Level O, ∃! z : Gal(Ω/E) → Level O,
        Realizes (modMap O) ((reduce O).comp e) T.γ a b z ∧
        (fun g (_ : Unit) ↦ z g) ∈ selmerModule T.ρ (support T) T.classRelations (Level O) := by
  obtain ⟨O,v,S,γ₀,T,e,above,_,places,ρ,ker,_,step,_,beta,level⟩ := named_level_two
  have marker := datum_marker T e ρ ker step
  refine ⟨O,S,γ₀,T,e,level,beta,ρ,marker,?_⟩
  intro a b
  obtain ⟨z,rep,unique⟩ := realizes_unique (modMap O) ((reduce O).comp e) T.γ marker a b
  exact ⟨z,⟨rep,mem_named_module T e ρ marker (places_over_five T v above places) rep⟩,fun x h ↦ unique x h.1⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Action
