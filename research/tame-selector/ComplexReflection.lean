import CanonicalUnit

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField Pointwise

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

def mirror : G := cmConj.restrictNormal F

theorem twice (x : F) : mirror (mirror x)=x := by
  apply (algebraMap F Ω).injective
  rw [show algebraMap F Ω (mirror (mirror x))=cmConj (algebraMap F Ω (mirror x)) from cmConj.restrictNormal_commutes F _,
    show algebraMap F Ω (mirror x)=cmConj (algebraMap F Ω x) from cmConj.restrictNormal_commutes F _,cmConj_cmConj]

theorem mirror_ne_one : mirror≠1 := by
  intro trivial
  apply bar_nontrivial
  apply Equiv.ext
  intro a
  let y : F := ⟨a.val,IntermediateField.subset_adjoin E _ a.property⟩
  have fixed : mirror y=y := DFunLike.congr_fun trivial y
  apply Subtype.ext
  change cmConj a.val=a.val
  exact ((cmConj.restrictNormal_commutes F y).symm).trans (congrArg (algebraMap F Ω) fixed)

def reflectedZero : Fin 3 := permEquiv mirror 0

private theorem transposition : ∀ p : Equiv.Perm (Fin 3), p^2=1 → p≠1 → p=assignment false (p 0) := by decide

theorem reflection : permEquiv mirror=assignment false reflectedZero := by
  apply transposition
  · rw [←map_pow,show mirror^2=1 from AlgEquiv.ext (fun x ↦ by simpa [pow_two] using twice x),map_one]
  · exact fun eq ↦ mirror_ne_one (permEquiv.injective (eq.trans (map_one permEquiv).symm))

def mirrorKernel : character.ker →* character.ker where
  toFun h := ⟨conjGal h.val,by
    have eq := conjugate_inverse h.val⁻¹
    rw [map_inv conjGal,inv_inv] at eq
    exact eq.trans (h⁻¹).property⟩
  map_one' := Subtype.ext (map_one conjGal)
  map_mul' g h := Subtype.ext (map_mul conjGal _ _)

theorem mirror_artin (h : character.ker) (x : (𝔸f F)ˣ) (marked : artinMap character.ker x=h) :
    artinMap character.ker (forward mirror x)=mirrorKernel h := by
  apply transport_class mirror.toRingEquiv marked cmConj.toRingHom
  · intro a
    have inv : mirror.symm a=mirror a := mirror.injective ((mirror.apply_symm_apply a).trans (twice a).symm)
    change cmConj ((algebraMap F Ω) a)=algebraMap F Ω (mirror.symm a)
    rw [inv];exact (cmConj.restrictNormal_commutes F a).symm
  · exact cmConj_conjGal_smul h.val

theorem flip_labels : ∀ (b : Bool) (j d : Fin 3),
    (assignment false d).trans (assignment b j)=assignment (!b) (indexAt b j d) := by decide

theorem entry_reflect (s : Site) (b : Bool) (j : Fin 3) (x : (𝔸f F)ˣ) :
    s.entry b j (forward mirror x)=s.entry (!b) (indexAt b j reflectedZero) x := by
  change s.localLog (s.input (s.embedding (assignment b j)) _)=s.localLog (s.input _ _)
  rw [forward,s.input_automorphism,s.embedding_comp,reflection,flip_labels]

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
