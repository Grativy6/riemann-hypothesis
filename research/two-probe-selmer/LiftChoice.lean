import OnePlace

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

private theorem entry_elsewhere (s : Site) (b : Bool) (j : Fin 3) (other : (s,b,j)≠marked)
    (u : (LocField (namedPlace marked))ˣ) : s.entry b j (locIdele (namedPlace marked) u)=1 := by
  let e := s.embedding (assignment b j)
  have eq : s.input e (locIdele (namedPlace marked) u)=s.input e 1 := by
    apply s.same_input_at
    change ideleAt (namedPlace (s,b,j)) (locIdele (namedPlace marked) u) = _
    rw [ideleAt_locIdele_of_ne (named_injective.ne other) _,map_one]
    rfl
  change s.localLog (s.input e _)=1
  rw [eq,map_one,map_one]

variable {A : Type*} [CommRing A]

/-- An idele supported at this single marked place has one local logarithm.
Its coefficient is the first positive parameter, for every unit in that completion. -/
theorem supported_value (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (u : (LocField (namedPlace marked))ˣ) :
    (productReading (localReadings k ξ t) (locIdele (namedPlace marked) u)).toAdd =
      t .first true*k (Site.first.entry true 0 (locIdele (namedPlace marked) u)).toAdd := by
  have minus (j) := entry_elsewhere .first false j (by simp [marked]) u
  have second (b j) := entry_elsewhere .second b j (by simp [marked]) u
  have plus1 := entry_elsewhere .first true 1 (by decide) u
  have plus2 := entry_elsewhere .first true 2 (by decide) u
  simp [product_local,pairReading,site_value,Fin.sum_univ_three,weight,minus,second,plus1,plus2]

/-- A single residue digit describes an inertia representative across the entire
two-prime ray family. Its local preimage is chosen before any character data. -/
theorem inertia_coefficient (g : character.ker) (hg : g ∈ inertiaGroup character.ker (placeOver (namedPlace marked))) :
    ∃ d : ZMod 289, ∀ (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
      (μ : character.ker →* Multiplicative A), Matches k ξ t μ → (μ g).toAdd=t .first true*k d := by
  let w := namedPlace marked
  obtain ⟨u,unit,localEq⟩ := w.isPlaceOver_placeOver.exists_localArtin_eq_of_mem_inertiaGroup hg
  have matched : artinMap character.ker (locIdele w u)=g := by
    rw [artinMap_locIdele];exact w.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq localEq
  refine ⟨(Site.first.entry true 0 (locIdele w u)).toAdd,?_⟩
  intro k ξ t μ m
  rw [m ⟨_,locIdele_mem_idelesUnitOff unit⟩ g matched,supported_value]

/-- Changing the Frobenius lift adds a multiple of the first unit reading.
The digit works for every member of this family. -/
theorem change_of_lift {f h : character.ker} (hf : IsFrob (placeOver (namedPlace marked)) 2869771 f)
    (hh : IsFrob (placeOver (namedPlace marked)) 2869771 h) :
    ∃ d : ZMod 289, ∀ (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
      (μ : character.ker →* Multiplicative A), Matches k ξ t μ →
        (μ h).toAdd=(μ f).toAdd+t .first true*k d := by
  have inertia : f⁻¹*h ∈ inertiaGroup character.ker (placeOver (namedPlace marked)) :=
    (hf.mul_iff (q':=1) (τ:=f⁻¹*h)).1 (by simpa using hh)
  obtain ⟨d,hd⟩ := inertia_coefficient (A:=A) _ inertia
  refine ⟨d,?_⟩
  intro k ξ t μ m
  have eq := hd k ξ t μ m
  rw [map_mul,map_inv,toAdd_mul,toAdd_inv] at eq
  linear_combination eq

/-- Conversely, multiplying the matched Frobenius by successive powers of
the fixed inertia probe realizes every residue offset. -/
theorem shift_realized (p f : character.ker)
    (inertia : p ∈ inertiaGroup character.ker (placeOver (namedPlace marked)))
    (hp : artinMap character.ker (probeUnit marked)=p)
    (hf : IsFrob (placeOver (namedPlace marked)) 2869771 f) (n : ℕ) :
    IsFrob (placeOver (namedPlace marked)) 2869771 (p^n*f) ∧
    ∀ (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) (μ : character.ker →* Multiplicative A),
      Matches k ξ t μ → (μ (p^n*f)).toAdd=(μ f).toAdd+n • t .first true := by
  have one : IsFrob (placeOver (namedPlace marked)) 1 (p^n) := pow_mem inertia n
  refine ⟨by simpa only [one_mul] using (one.mul_iff (q':=2869771) (τ:=f)).2 hf,?_⟩
  intro k ξ t μ m
  have val := (congrArg Multiplicative.toAdd (m ⟨_,probe_allowed marked⟩ p hp)).trans
    (probe_value k ξ t .first true)
  rw [map_mul,map_pow,toAdd_mul,toAdd_pow,val,add_comm]

/-- When the positive parameter at the first prime vanishes, this character
kills the entire inertia group at the marked place, including all unit lifts. -/
theorem quiet_inertia (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ) (quiet : t .first true=0)
    (g : character.ker) (inertia : g ∈ inertiaGroup character.ker (placeOver (namedPlace marked))) : μ g=1 := by
  obtain ⟨d,hd⟩ := inertia_coefficient (A:=A) g inertia
  apply Multiplicative.toAdd.injective
  simpa only [quiet,zero_mul,toAdd_one] using hd k ξ t μ m

/-- Changing the arithmetic Frobenius representative preserves the response
of an input which vanishes on this inertia group. -/
theorem silent_frobenius (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E))
    (marker : character γ=xi) {y : A} {z : Gal(Ω/E) → A}
    (rep : Realizes k r γ (0+y) (aligned r γ*0+(aligned r γ)^2*y) z)
    {f h : character.ker} (hf : IsFrob (placeOver (namedPlace marked)) 2869771 f)
    (hh : IsFrob (placeOver (namedPlace marked)) 2869771 h) : z h.val=z f.val := by
  obtain ⟨t,μ,ha,hb,m,res⟩ := rep
  let ξ := aligned r γ
  have zero : (t .first true,t .first false)=((0:A),y) :=
    (coordinates_bijective k ξ (aligned_weight r γ marker).1).1 (Prod.ext ha hb)
  have inertia : f⁻¹*h ∈ inertiaGroup character.ker (placeOver (namedPlace marked)) :=
    (hf.mul_iff (q':=1) (τ:=f⁻¹*h)).1 (by simpa using hh)
  have dead := quiet_inertia k ξ t μ m (congrArg Prod.fst zero) _ inertia
  rw [map_mul,map_inv,inv_mul_eq_one] at dead
  rw [res.2.2 h,res.2.2 f,dead]

private theorem section_of_triangular {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
    (T : SelmerDatum 17 S γ₀ O.val Unit) (p f : character.ker) (c d : ModuleAt T)
    (c1 : c.val p.val ()=1) (d0 : d.val p.val ()=0) (d1 : d.val f.val ()=1) :
    ∃ put : Level O × Level O →ₗ[O.val] ModuleAt T, Function.RightInverse put (readTwo T p f) := by
  apply section_of_probes
  intro x y
  refine ⟨multiple T c x + multiple T d (y-x*c.val f.val ()),?_,?_⟩
  · change x*c.val p.val ()+(y-x*c.val f.val ())*d.val p.val ()=x
    rw [c1,d0,mul_one,mul_zero,add_zero]
  · change x*c.val f.val ()+(y-x*c.val f.val ())*d.val f.val ()=y
    rw [d1,mul_one];abel

/-- The exact individual formula is anchored to the rational uniformiser, but
the split two-coordinate readout works for every arithmetic Frobenius at the
same marked place. The local unit representative is fixed once for all lifts. -/
theorem every_frobenius :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧
      T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧ (17:Level O)≠0 ∧
      ∃ p : character.ker, p ∈ inertiaGroup character.ker (placeOver (namedPlace marked)) ∧
      artinMap character.ker (probeUnit marked)=p ∧
      (∃ f : character.ker, IsFrob (placeOver (namedPlace marked)) 2869771 f) ∧
      ∀ f : character.ker, IsFrob (placeOver (namedPlace marked)) 2869771 f →
        ∃ put : Level O × Level O →ₗ[O.val] ModuleAt T, Function.RightInverse put (readTwo T p f) := by
  obtain ⟨O,S,γ₀,T,e,level,beta,ρ,marker,family⟩ := named_family
  obtain ⟨p,inertia,hp⟩ := marked_inertia
  obtain ⟨f,hf,matched⟩ := chosen_frobenius .first true 0
  refine ⟨O,S,γ₀,T,e,level,beta,ρ,seventeen_survives O,p,inertia,hp,⟨f,hf⟩,?_⟩
  intro h hh
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  let y : Level O := -(117+134*ξ)
  obtain ⟨c,⟨repC,memC⟩,_⟩ := family (1+0) (ξ*1+ξ^2*0)
  obtain ⟨d,⟨repD,memD⟩,_⟩ := family (0+y) (ξ*0+ξ^2*y)
  obtain ⟨c1,_⟩ := local_pair (modMap O) r T.γ marker p f hp matched repC
  obtain ⟨d0,df⟩ := local_pair (modMap O) r T.γ marker p f hp matched repD
  refine section_of_triangular T p h ⟨_,memC⟩ ⟨_,memD⟩ c1 d0 ?_
  change d h.val=1
  rw [silent_frobenius (modMap O) r T.γ marker repD hf hh,df]
  change -((75+15*ξ)*0+(68+247*ξ)*(-(117+134*ξ)))=1
  rw [mul_zero,zero_add,mul_neg,neg_neg,other_input_inverse (modMap O) ξ (aligned_weight r T.γ marker).1]

end New.Selmer.ClassTransfer.Sextic.Ray.Action
