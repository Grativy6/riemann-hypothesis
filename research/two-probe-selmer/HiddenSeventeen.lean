import LiftChoice

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

variable {A : Type*} [CommRing A]

/-- For input (0,17) the matched arithmetic Frobenius has this value in every
receiving ring. -/
theorem first_scratch_value (k : ZMod 289 →+* A) (ξ : A) :
    -((75+15*ξ)*0+(68+247*ξ)*17) = 136*ξ := by
  have kill : (289:A)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
  linear_combination -(4+15*ξ)*kill

/-- The measured value cannot vanish if 17 survives in the actual coefficient
ring: multiplication by an explicit scalar recovers 17. -/
theorem scratch_recovery (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) :
    (-36*ξ^2)*(136*ξ)=17 := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  have kill : (289:A)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
  calc _ = (-4896:A)*ξ^3 := by ring
       _ = 17 := by rw [cube];linear_combination -17*kill

/-- An explicit nonzero reading in the named untied module. The inertia
probe reads zero and every arithmetic Frobenius at this same place reads
136 times the aligned cube root. -/
theorem named_scratch :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
      (p : character.ker) (z : Gal(Ω/E) → Level O),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧
      T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T ∧
      p ∈ inertiaGroup character.ker (placeOver (namedPlace marked)) ∧
      artinMap character.ker (probeUnit marked)=p ∧ z p.val=0 ∧
      (136*aligned ((reduce O).comp e) T.γ : Level O)≠0 ∧
      (∃ f : character.ker, IsFrob (placeOver (namedPlace marked)) 2869771 f) ∧
      ∀ f : character.ker, IsFrob (placeOver (namedPlace marked)) 2869771 f →
        z f.val=136*aligned ((reduce O).comp e) T.γ := by
  obtain ⟨O,S,γ₀,T,e,level,beta,ρ,marker,family⟩ := named_family
  obtain ⟨p,inertia,hp⟩ := marked_inertia
  obtain ⟨f,hf,matched⟩ := chosen_frobenius .first true 0
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  obtain ⟨z,⟨rep,mem⟩,_⟩ := family (0+17) (ξ*0+ξ^2*17)
  obtain ⟨unit,fval⟩ := local_pair (modMap O) r T.γ marker p f hp matched rep
  refine ⟨O,S,γ₀,T,e,p,z,level,beta,ρ,mem,inertia,hp,unit,?_,⟨f,hf⟩,?_⟩
  · intro dead
    have exactValue := scratch_recovery (modMap O) ξ (aligned_weight r T.γ marker).1
    change (136:Level O)*ξ=0 at dead
    rw [dead,mul_zero] at exactValue
    exact seventeen_survives O exactValue.symm
  · intro h hh
    exact (silent_frobenius (modMap O) r T.γ marker rep hf hh).trans
      (fval.trans (first_scratch_value (modMap O) ξ))

end New.Selmer.ClassTransfer.Sextic.Ray.Action
