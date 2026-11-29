import NamedSelmer

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
abbrev ModuleAt (T : SelmerDatum 17 S γ₀ O.val Unit) :=
  selmerModule T.ρ (support T) T.classRelations (Level O)

/-- Evaluate the same two representatives on every class in the module. -/
def readTwo (T : SelmerDatum 17 S γ₀ O.val Unit) (p m : character.ker) :
    ModuleAt T →ₗ[O.val] Level O × Level O where
  toFun c := (c.val p.val (),c.val m.val ())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Scalars in the quotient can multiply a class. Lifting a scalar to O proves
membership using the original O-submodule structure. -/
def multiple (T : SelmerDatum 17 S γ₀ O.val Unit) (c : ModuleAt T) :
    Level O →ₗ[O.val] ModuleAt T where
  toFun a := ⟨fun g i ↦ a*c.val g i, by
    obtain ⟨o,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact (ModuleAt T).smul_mem o c.property⟩
  map_add' a b := by
    apply Subtype.ext
    funext g i
    exact add_mul a b _
  map_smul' o a := by
    apply Subtype.ext
    funext g i
    exact mul_assoc (reduce O o) a _

theorem two_values {A : Type*} [CommRing A]
    (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E)) (marker : character γ=xi)
    (p m : character.ker) (hp : artinMap character.ker (probeUnit (.first,true,0))=p)
    (hm : artinMap character.ker (probeUnit (.first,false,0))=m)
    {x y : A} {z : Gal(Ω/E) → A}
    (rep : Realizes k r γ (x+y) (aligned r γ*x+(aligned r γ)^2*y) z) :
    z p.val=x ∧ z m.val=y := by
  obtain ⟨t,μ,ha,hb,law,res⟩ := rep
  have eq : (t .first true,t .first false)=(x,y) := (coordinates_bijective k _ (aligned_weight r γ marker).1).1
    (show (t .first true+t .first false,aligned r γ*t .first true+(aligned r γ)^2*t .first false)=
      (x+y,aligned r γ*x+(aligned r γ)^2*y) from Prod.ext ha hb)
  have one (b : Bool) (h : character.ker) (marked : artinMap character.ker (probeUnit (.first,b,0))=h) :
      z h.val=t .first b := (res.2.2 h).trans
    ((congrArg Multiplicative.toAdd (law ⟨_,probe_allowed (.first,b,0)⟩ h marked)).trans
      (probe_value k _ t .first b))
  exact ⟨(one true p hp).trans (congrArg Prod.fst eq),(one false m hm).trans (congrArg Prod.snd eq)⟩

/-- Two independently prescribable values have an O-linear section because
the quotient coefficients can multiply classes in the ambient module. -/
theorem section_of_probes (T : SelmerDatum 17 S γ₀ O.val Unit) (p m : character.ker)
    (both : ∀ x y : Level O, ∃ c : ModuleAt T, c.val p.val ()=x ∧ c.val m.val ()=y) :
    ∃ put : Level O × Level O →ₗ[O.val] ModuleAt T, Function.RightInverse put (readTwo T p m) := by
  obtain ⟨pos,p1,p0⟩ := both 1 0
  obtain ⟨neg,m0,m1⟩ := both 0 1
  refine ⟨(multiple T pos).coprod (multiple T neg),?_⟩
  rintro ⟨x,y⟩
  apply Prod.ext
  · change x*pos.val p.val ()+y*neg.val p.val ()=x
    rw [p1,m0,mul_one,mul_zero,add_zero]
  · change x*pos.val m.val ()+y*neg.val m.val ()=y
    rw [p0,m1,mul_zero,mul_one,zero_add]

/-- The two first-prime unit probes give a split O-linear surjection from the
actual untied module. Both readings use one fixed choice of Artin representatives. -/
theorem split_for (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
    (marker : character T.γ=xi)
    (family : ∀ a b : Level O, ∃ z : Gal(Ω/E) → Level O,
      Realizes (modMap O) ((reduce O).comp e) T.γ a b z ∧ (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T) :
    ∃ p m : character.ker, artinMap character.ker (probeUnit (.first,true,0))=p ∧
      artinMap character.ker (probeUnit (.first,false,0))=m ∧
      ∃ put : Level O × Level O →ₗ[O.val] ModuleAt T, Function.RightInverse put (readTwo T p m) := by
  obtain ⟨p,hp⟩ : ∃ p : character.ker, (p : TopologicalAbelianization character.ker)=
      artinMap character.ker (probeUnit (.first,true,0)) := QuotientGroup.mk_surjective _
  obtain ⟨m,hm⟩ : ∃ m : character.ker, (m : TopologicalAbelianization character.ker)=
      artinMap character.ker (probeUnit (.first,false,0)) := QuotientGroup.mk_surjective _
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  have both (x y : Level O) : ∃ c : ModuleAt T, c.val p.val ()=x ∧ c.val m.val ()=y := by
    obtain ⟨z,rep,mem⟩ := family (x+y) (ξ*x+ξ^2*y)
    exact ⟨⟨_,mem⟩,two_values (modMap O) r T.γ marker p m hp.symm hm.symm rep⟩
  exact ⟨p,m,hp.symm,hm.symm,section_of_probes T p m both⟩

/-- At level 17² the original cubic has an untied Selmer module with a direct
summand consisting of two full residue coordinates. -/
theorem named_split :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧
      T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (17:Level O)≠0 ∧ ∃ p m : character.ker,
      artinMap character.ker (probeUnit (.first,true,0))=p ∧
      artinMap character.ker (probeUnit (.first,false,0))=m ∧
      ∃ put : Level O × Level O →ₗ[O.val] ModuleAt T, Function.RightInverse put (readTwo T p m) := by
  obtain ⟨O,S,γ₀,T,e,level,beta,ρ,marker,family⟩ := named_family
  exact ⟨O,S,γ₀,T,e,level,beta,ρ,seventeen_survives O,split_for T e marker fun a b ↦ (family a b).exists⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Action
