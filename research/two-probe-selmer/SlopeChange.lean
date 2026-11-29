import HiddenSeventeen

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

/-- A change of arithmetic lift can take a slope-one equation outside every
finite slope in the old coordinates. Here both lifts, the inertia probe and
the normalized class belong to the named two-prime example. -/
theorem named_slope_boundary :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
      (p f : character.ker) (z : Gal(Ω/E) → Level O),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧
      T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T ∧
      p ∈ inertiaGroup character.ker (placeOver (namedPlace marked)) ∧
      artinMap character.ker (probeUnit marked)=p ∧
      artinMap character.ker (rationalAt marked)=(f⁻¹ : character.ker) ∧
      IsFrob (placeOver (namedPlace marked)) 2869771 f ∧
      IsFrob (placeOver (namedPlace marked)) 2869771 (p*f) ∧
      z p.val=1 ∧ z f.val=0 ∧ z (p*f).val=z p.val ∧
      ∀ s : Level O, z p.val≠s*z f.val := by
  obtain ⟨O,S,γ₀,T,e,level,beta,ρ,marker,family⟩ := named_family
  let : Nontrivial (Level O) := ⟨⟨17,0,seventeen_survives O⟩⟩
  obtain ⟨p,inertia,hp⟩ := marked_inertia
  obtain ⟨f,hf,matched⟩ := chosen_frobenius .first true 0
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  let y := -((117+134*ξ)*(75+15*ξ))
  obtain ⟨z,⟨rep,mem⟩,_⟩ := family (1+y) (ξ*1+ξ^2*y)
  obtain ⟨unit,fval⟩ := local_pair (modMap O) r T.γ marker p f hp matched rep
  have zero : z f.val=0 := by
    rw [fval]
    change -((75+15*ξ)*1+(68+247*ξ)*(-((117+134*ξ)*(75+15*ξ))))=0
    rw [mul_one,mul_neg,←mul_assoc (68+247*ξ),other_input_inverse (modMap O) ξ (aligned_weight r T.γ marker).1]
    ring
  have newFrob : IsFrob (placeOver (namedPlace marked)) 2869771 (p*f) :=
    by simpa only [one_mul] using
      ((show IsFrob (placeOver (namedPlace marked)) 1 p from inertia).mul_iff (q':=2869771) (τ:=f)).2 hf
  obtain ⟨t,μ,_,_,_,hz⟩ := rep
  refine ⟨O,S,γ₀,T,e,p,f,z,level,beta,ρ,mem,inertia,hp,matched,hf,newFrob,unit,zero,?_,?_⟩
  · change z (p.val*f.val)=z p.val
    rw [hz.1,zero,mul_zero,add_zero]
  · intro s
    rw [unit,zero,mul_zero]
    exact one_ne_zero

end New.Selmer.ClassTransfer.Sextic.Ray.Action
