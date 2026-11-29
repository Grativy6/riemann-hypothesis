import TwoProbeSplit
import NumericIndividual

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

variable {A : Type*} [CommRing A]

private theorem modulus (k : ZMod 289 →+* A) : (289:A)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)

/-- In the two actual unit-probe coordinates, this one-place uniformiser has
a unit coefficient on the second input. -/
theorem first_uniformiser (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (x y : A) :
    individual ξ .first true 0 (x+y) (ξ*x+ξ^2*y) = (75+15*ξ)*x+(68+247*ξ)*y := by
  rw [numeric_individual k ξ cubic]
  change 1*((282+90*ξ)*(x+y)+(132+207*ξ)*(ξ*x+ξ^2*y)) = _
  linear_combination (207*x+(207*ξ-75)*y)*cubic+((1-ξ)*y)*modulus k

theorem other_input_inverse (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) :
    (68+247*ξ)*(117+134*ξ)=1 := by
  linear_combination 33098*cubic+(17*ξ-87)*modulus k

abbrev marked : Position := (.first,true,0)

/-- Choose an actual inertia representative for the unit probe at the first
positive marked place. The Frobenius below is taken in this same local group. -/
theorem marked_inertia :
    ∃ g : character.ker, g ∈ inertiaGroup character.ker (placeOver (namedPlace marked)) ∧
      artinMap character.ker (probeUnit marked)=g := by
  let w := namedPlace marked
  have off : w ∉ S17 := underlying_off_seventeen (.inl ⟨w,named_divides marked⟩)
  have unit := (mem_idelesUnitOff.1 (probe_allowed marked)) w off
  change Valued.v (ideleAt w (probeUnit marked)).val=1 at unit
  rw [probeUnit,ideleAt_locIdele] at unit
  obtain ⟨g,hg,localEq⟩ := w.isPlaceOver_placeOver.exists_mem_inertiaGroup_localArtin_eq (Γ:=character.ker) unit
  exact ⟨g.val,hg,by rw [probeUnit,artinMap_locIdele]; exact w.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq localEq⟩

/-- Read the two coordinates on an inertia representative and a matched
arithmetic Frobenius at this single place of norm 2,869,771. -/
theorem local_pair (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E))
    (marker : character γ=xi) (p f : character.ker)
    (hp : artinMap character.ker (probeUnit marked)=p)
    (hf : artinMap character.ker (rationalAt marked)=(f⁻¹ : character.ker))
    {x y : A} {z : Gal(Ω/E) → A}
    (rep : Realizes k r γ (x+y) (aligned r γ*x+(aligned r γ)^2*y) z) :
    z p.val=x ∧ z f.val = -((75+15*aligned r γ)*x+(68+247*aligned r γ)*y) := by
  obtain ⟨m,hm⟩ : ∃ m : character.ker, (m : TopologicalAbelianization character.ker) =
      artinMap character.ker (probeUnit (.first,false,0)) := QuotientGroup.mk_surjective _
  refine ⟨(two_values k r γ marker p m hp hm.symm rep).1,?_⟩
  obtain ⟨t,μ,zcoord,wcoord,agrees,norm⟩ := rep
  have cubic := (aligned_weight r γ marker).1
  have value := individual_of_matches k _ cubic t μ agrees .first true 0 f⁻¹ hf
  rw [map_inv,toAdd_inv,zcoord,wcoord,first_uniformiser k _ cubic] at value
  exact (norm.2.2 f).trans (neg_eq_iff_eq_neg.1 value)

/-- Full two-coordinate readout at one actual sextic decomposition group of
the named untied Selmer module. The coefficient precision retains 17. -/
theorem named_one_place :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧
      T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧ (17:Level O)≠0 ∧
      ∃ p f : character.ker, p ∈ inertiaGroup character.ker (placeOver (namedPlace marked)) ∧
      IsFrob (placeOver (namedPlace marked)) 2869771 f ∧
      artinMap character.ker (probeUnit marked)=p ∧ artinMap character.ker (rationalAt marked)=(f⁻¹ : character.ker) ∧
      ∃ put : Level O × Level O →ₗ[O.val] ModuleAt T, Function.RightInverse put (readTwo T p f) := by
  obtain ⟨O,S,γ₀,T,e,level,beta,ρ,marker,family⟩ := named_family
  obtain ⟨p,inertia,hp⟩ := marked_inertia
  obtain ⟨f,frob,hf⟩ := chosen_frobenius .first true 0
  refine ⟨O,S,γ₀,T,e,level,beta,ρ,seventeen_survives O,p,f,inertia,frob,hp,hf,?_⟩
  apply section_of_probes
  intro x v
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  let y := (117+134*ξ)*(-v-(75+15*ξ)*x)
  obtain ⟨z,⟨rep,mem⟩,_⟩ := family (x+y) (ξ*x+ξ^2*y)
  obtain ⟨unit,fval⟩ := local_pair (modMap O) r T.γ marker p f hp hf rep
  refine ⟨⟨_,mem⟩,unit,?_⟩
  change z f.val=v
  rw [fval]
  change -((75+15*ξ)*x+(68+247*ξ)*((117+134*ξ)*(-v-(75+15*ξ)*x)))=v
  rw [←mul_assoc (68+247*ξ),other_input_inverse (modMap O) ξ (aligned_weight r T.γ marker).1,one_mul]
  abel

end New.Selmer.ClassTransfer.Sextic.Ray.Action
