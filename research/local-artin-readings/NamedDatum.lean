import CubicSource
import CubicExistence

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open Polynomial IsLocalRing IsDiscreteValuationRing Module
open scoped NumberField Classical New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra
private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Choose a primitive triangle in a coefficient ring. Sending ξ to its chosen
vertex sends the presentation of the quadratic source ring into that actual ring. -/
def coefficientMap (O : CoeffRing 17) (z : O.val) (cube : z^3=1) (nontrivial : z≠1) :
    SourceRing →+* O.val := by
  apply AdjoinRoot.lift (algebraMap ℤ_[17] O.val) z
  have poly : z^2+z+1=0 :=
    (mul_eq_zero.1 (show (z-1)*(z^2+z+1)=0 by linear_combination cube)).resolve_left
      (sub_ne_zero.2 nontrivial)
  simpa [secondPoly] using poly

theorem coefficientMap_xi (O : CoeffRing 17) (z : O.val) (cube : z^3=1) (nontrivial : z≠1) :
    coefficientMap O z cube nontrivial xi=z := by
  simp [coefficientMap,xi]

/-- Both embeddings of the cubic character have the same kernel on the absolute
Galois group. Here a nonidentity value must stay a nonidentity cube root. -/
theorem coefficientMap_kernel (O : CoeffRing 17) (z : O.val) (cube : z^3=1) (nz : z≠1)
    (g : Gal(Ω/E)) : coefficientMap O z cube nz (character g)=1 ↔ character g=1 := by
  constructor
  · intro mapped
    by_contra different
    have poly : (character g)^2+character g+1=0 :=
      (mul_eq_zero.1 (show (character g-1)*((character g)^2+character g+1)=0 by
        linear_combination value_cube g)).resolve_left (sub_ne_zero.2 different)
    have image := congrArg (coefficientMap O z cube nz) poly
    simp [mapped] at image
    norm_num at image
  · intro trivial
    rw [trivial,map_one]

/-- The place over 5 and normalizing element are fixed before choosing any
coefficient ring. The project's rank-one Selmer datum uses the character of the
specified splitting field and has the strict condition above 17 and baseline zero. -/
theorem named_datum :
    ∃ v ∈ placesDividing E 5, ∃ γ ∈ inertiaGroup Gal(Ω/E) (placeOver v), character γ=xi ∧
      ∀ (O : CoeffRing 17) (z : O.val) (cube : z^3=1) (nz : z≠1),
        ∃ (S : Finset (FinPlace E)) (T : SelmerDatum 17 S γ O.val Unit),
          S=insert v (placesDividing E 17).toFinite.toFinset ∧
          T.ρ=DatumAudit.lineRep ((coefficientMap O z cube nz).toMonoidHom.comp character) ∧
          (∀ w, T.Z w=⊥) ∧ T.ζ=z ∧ T.β=0 := by
  obtain ⟨v,hv,γ,hγ,hit,source,-,-⟩ := normalized_source
  refine ⟨v,hv,γ,hγ,hit,?_⟩
  intro O z cube nz
  let e := coefficientMap O z cube nz
  have takes : e (character γ)=z := by rw [hit];exact coefficientMap_xi O z cube nz
  have no_three : v ∉ placesDividing E 3 := by
    intro h3
    have h5 : (5:𝓞 E) ∈ v.asIdeal := hv
    have one : (1:𝓞 E) ∈ v.asIdeal := by
      convert v.asIdeal.sub_mem (v.asIdeal.add_mem h3 h3) h5 using 1
      norm_num
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 one)
  have star_v : star v=v := unique_five (star_mem_placesDividing.2 hv) hv
  let H : DatumAudit.Cubic.Source E O := {
    place := v
    character := e.toMonoidHom.comp character
    fromU1 := source.map e.toMonoidHom
    cube := fun g ↦ by change (e (character g))^3=1;rw [←map_pow,value_cube,map_one]
    away_three := fun h ↦ h.elim no_three (fun h' ↦ no_three (star_v ▸ h'))
    g₀ := γ
    inertia := ⟨v,rfl,placeOver v,v.isPlaceOver_placeOver,hγ⟩
    detects := fun h ↦ nz (takes.symm.trans h) }
  have hcyc := DatumAudit.Cubic.Seven.exists_cyc_two O
  refine ⟨H.places,H.datum hcyc,?_,rfl,fun _ ↦ rfl,takes,H.beta_zero hcyc⟩
  simp [DatumAudit.Cubic.Source.places,DatumAudit.Cubic.Source.marked,H,star_v]

/-- A coefficient ring in the project's directed system contains a primitive cube root
and has enough residue classes for level two. In this actual datum the normalizer is
over five, the character is the specified root action, and the baseline is zero. -/
theorem named_level_two :
    ∃ (O : CoeffRing 17) (v : FinPlace E) (S : Finset (FinPlace E)) (γ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ O.val Unit) (e : SourceRing →+* O.val),
      v ∈ placesDividing E 5 ∧ γ ∈ inertiaGroup Gal(Ω/E) (placeOver v) ∧
      S=insert v (placesDividing E 17).toFinite.toFinset ∧
      T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (∀ g, e (character g)=1 ↔ ∀ r : Roots, g r.val=r.val) ∧
      (∀ w, T.Z w=⊥) ∧ T.ζ=e xi ∧ T.ζ≠1 ∧ T.β=0 ∧
      IsTorsionLevel (fun _ : Unit ↦ T) 2 := by
  obtain ⟨v,hv,γ,hγ,_,family⟩ := named_datum
  obtain ⟨z,primitive⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (PadicAlgCl 17) 3
  let zint : intQpBar 17 := ⟨z,(primitive.isOfFinOrder (by decide)).norm_eq_one.le⟩
  obtain ⟨O,card,chosenRoot,hlift⟩ := ((frequently_lt_card_residueField 17 4).and_eventually
    (CoeffRing.eventually_exists_toIntQpBar_eq (fun _ : Unit ↦ zint))).exists
  let u := chosenRoot ()
  have lift : (u : PadicAlgCl 17)=z := congrArg Subtype.val (hlift ())
  have cube : u^3=1 := Subtype.ext (by simpa [lift] using primitive.pow_eq_one)
  have nz : u≠1 := fun e ↦ primitive.ne_one (by decide) (lift.symm.trans (congrArg Subtype.val e))
  obtain ⟨S,T,places,rep,strict,normalizer,beta⟩ := family O u cube nz
  let e := coefficientMap O u cube nz
  refine ⟨O,v,S,γ,T,e,hv,hγ,places,rep,?_,strict,normalizer.trans (coefficientMap_xi O u cube nz).symm,
    normalizer ▸ nz,beta,?_,?_⟩
  · intro g
    exact (coefficientMap_kernel O u cube nz g).trans (kernel_iff_fixes_roots g)
  · intro _
    simp [beta]
  · intro _
    simpa [addVal_pow,nsmul_eq_mul,←mul_assoc, show (2 : ℕ∞)*2=4 by norm_num] using card

end New.Selmer.CriticalDepth.Seven
