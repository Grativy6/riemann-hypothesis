import TameRatio

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Function Filter NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField Topology New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

def generatorUnit (p : Position) : (LocField (namedPlace p))ˣ :=
  Units.map (algebraMap F (LocField (namedPlace p))).toMonoidHom p.1.fieldGenerator

theorem unit_probe_digit (p : Position) : slotLog p (generatorUnit p)=1 := by
  change (p.1.entry p.2.1 p.2.2 (probeUnit p)).toAdd=1
  have h := p.1.entry_probe p.2.1 p.2.2 p
  simpa only [Prod.mk.eta,↓reduceIte] using h

theorem probe_inertia (p : Position) :
    ∃ i : inertiaGroup character.ker (closureAt p), artinMap character.ker (probeUnit p)=i.val := by
  let w := namedPlace p
  have off : w ∉ S17 := fun here ↦ (show ¬p.1.q∣17 by cases p.1 <;> decide)
    ((w.natCast_mem_iff_dvd (p:=p.1.q) (named_divides p)).1 here)
  have unit := (mem_idelesUnitOff.1 (probe_allowed p)) w off
  change Valued.v (ideleAt w (probeUnit p)).val=1 at unit
  rw [probeUnit,ideleAt_locIdele] at unit
  obtain ⟨g,hg,localEq⟩ := w.isPlaceOver_placeOver.exists_mem_inertiaGroup_localArtin_eq (Γ:=character.ker) unit
  exact ⟨⟨g.val,hg⟩,by rw [probeUnit,artinMap_locIdele];exact w.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq localEq⟩

theorem exponent_unit (p : Position) : (closureAt p).valuation (289:Ω)=1 :=
  (lies p).valuation_natCast_eq_one_iff.2 (fun h ↦
    (show ¬p.1.q∣289 by cases p.1 <;> decide)
      (((sitePlace p).natCast_mem_iff_dvd (p:=p.1.q) (base_above p)).1 h))

/-- Prescribe both unit coordinates at either prime. At the second site the
transfer determinant is 32 modulo 289, with inverse minus nine. -/
theorem request_at {A : Type*} [CommRing A] (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (s : Site) (x y : A) : ∃ a b : A, ∀ (t : Site → Bool → A)
      (μ : character.ker →* Multiplicative A), Matches k ξ t μ → Z t .first=a → W ξ t .first=b →
      t s true=x ∧ t s false=y := by
  let z := x+y
  let w := ξ*x+ξ^2*y
  have solve (t : Site → Bool → A) (h0 : Z t s=z) (h1 : W ξ t s=w) : t s true=x ∧ t s false=y := by
    have eq : (t s true,t s false)=(x,y) := (coordinates_bijective k ξ cubic).1 (Prod.ext h0 h1)
    exact Prod.mk.inj eq
  cases s with
  | first => exact ⟨z,w,fun t _ _ h0 h1 ↦ solve t h0 h1⟩
  | second =>
    refine ⟨-9*(254*z-51*w),-9*(-95*z+257*w),?_⟩
    intro t μ m h0 h1
    let : TopologicalSpace (Multiplicative A) := ⊥
    let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
    obtain ⟨a,b⟩ := fit_forces_graph k ξ cubic t μ (fits_of_matches k ξ t μ m)
    have kill : (289:A)=0 := by simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
    apply solve t
    · rw [a,h0,h1]
      linear_combination (-1882*z)*kill
    · rw [b,h0,h1]
      linear_combination (-1882*w)*kill

private theorem cube_weight {A : Type*} [CommRing A] (ξ : A) (cubic : ξ^2+ξ+1=0) (b : Bool) (j : Fin 3) :
    (weight ξ b j)^3=1 := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  have sixth : ξ^6=1 := by rw [show 6=3*2 by decide,pow_mul,cube,one_pow]
  cases b <;> fin_cases j <;> simp [weight,←pow_mul,cube,sixth]

private theorem unit_or_killed (d : ZMod 289) : IsUnit d ∨ 17*d=0 := by
  by_cases h : 17 ∣ d.val
  · obtain ⟨n,hn⟩ := h
    have eq : d=(17:ZMod 289)*n := by
      calc d=(d.val:ZMod 289) := (ZMod.natCast_zmod_val d).symm
           _ = _ := by rw [hn,Nat.cast_mul];rfl
    right
    rw [eq,←mul_assoc,show (17:ZMod 289)*17=0 by decide,zero_mul]
  · have cop : d.val.Coprime 17 := ((show Nat.Prime 17 by decide).coprime_iff_not_dvd.2 h).symm
    have c : d.val.Coprime 289 := (Nat.coprime_pow_right_iff (by decide : 0<2) d.val 17).2 cop
    exact Or.inl (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime d.val 289).2 c)

/-- The release's chosen tame generator, over the quadratic base at any of the
twelve named positions, has a unit residue digit. A nonunit would annihilate the
actual input 17 on that generator while the integral unit probe still reads it. -/
theorem tame_digit_unit (p : Position) : IsUnit (tameDigit p) := by
  apply (unit_or_killed (tameDigit p)).resolve_right
  intro dead
  obtain ⟨O,S,γ₀,T,e,_,_,ρ,marker,family⟩ := named_family
  let k := modMap O
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  obtain ⟨a,b,choose⟩ := request_at k ξ (aligned_weight r T.γ marker).1 p.1 17 17
  obtain ⟨z,⟨rep,mem⟩,_⟩ := family a b
  obtain ⟨t,μ,hz,hw,m,normal⟩ := rep
  obtain ⟨hp,hm⟩ := choose t μ m hz hw
  have pars : t p.1 p.2.1=17 := by cases p.2.1 <;> assumption
  have killed : (17:Level O)*k (tameDigit p)=0 := by simpa only [map_mul,map_ofNat,map_zero] using congrArg k dead
  have quiet : z (lies p).tameGenerator=0 := by
    rw [base_tame_reading k ξ t μ m z normal.2.2 p,unitWeight,pars,mul_assoc,killed,mul_zero]
  obtain ⟨i,symbol⟩ := probe_inertia p
  have probe : z i.val.val=weight ξ p.2.1 p.2.2*17 := by
    rw [normal.2.2 i.val,m ⟨_,probe_allowed p⟩ _ symbol]
    change (productReading (localReadings k ξ t) (locIdele (namedPlace p) (generatorUnit p))).toAdd=_
    rw [single_value,unit_probe_digit,map_one,mul_one,unitWeight,pars]
  let c (g : Gal(Ω/E)) (_ : Unit) := z g
  obtain ⟨hc,_,_,lc⟩ := mem_selmerModule_iff.1 mem
  have unram (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) (closureAt p)) : T.ρ g=1 := by
    rw [ρ,DatumAudit.lineRep_scalar]
    simp [base_group_fixes p.1 (lies p) (base_above p) g hg.left]
  have allZero := cocycle_eq_zero_on_inertia_of_tameGenerator (ρ:=T.ρ) (c:=c) (ℓ:=17) (M:=2) (m:=1)
    (fun v : Level O ↦ by
      change (289:ℕ) • v=0
      rw [nsmul_eq_mul];change (289:Level O)*v=0;rw [level_kills,zero_mul])
    (lies p) hc (fun g hg ↦ by simpa using unram g hg) (Filter.Eventually.of_forall unram)
    (⟨i.val.val,i.property⟩ : inertiaGroup Gal(Ω/E) (closureAt p))
    (by convert exponent_unit p using 1) lc (funext fun _ ↦ quiet)
  have zero : weight ξ p.2.1 p.2.2*(17:Level O)=0 := probe.symm.trans (congrFun allZero ())
  have nz := seventeen_survives O
  apply nz
  let u := weight ξ p.2.1 p.2.2
  have unit : u^2*u=1 := (pow_succ u 2).symm.trans (cube_weight ξ (aligned_weight r T.γ marker).1 _ _)
  calc (17:Level O) = (u^2*u)*17 := by rw [unit,one_mul]
       _ = 0 := by rw [mul_assoc,zero,mul_zero]

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
