import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

namespace New.Selmer.TamePrecisionControl

open Multiplicative

abbrev B := ZMod 4913
abbrev C := ZMod 289
def red : B →+* C := ZMod.castHom (by decide) _
abbrev U := (Units.map red.toMonoidHom).ker
abbrev G := (Multiplicative B ⋊[(TauCeti.affineAction B).comp U.subtype] U) × Multiplicative C

def linear (g : G) : B := g.1.right.val.val
def c (g : G) : B := g.1.left.toAdd

theorem cocycle (g h : G) : c (g*h)=c g+linear g*c h := by
  change ((g.1*h.1).left).toAdd=_
  rw [SemidirectProduct.mul_left,toAdd_mul]
  exact congrArg (g.1.left.toAdd+·) (TauCeti.affineAction_apply_toAdd g.1.right.val h.1.left)

theorem linear_reduces (g : G) : red (linear g)=1 :=
  congrArg Units.val (show Units.map red.toMonoidHom g.1.right.val=1 from g.1.right.property)

def selector : G →* Multiplicative C where
  toFun g := ofAdd (red (c g)-g.2.toAdd)
  map_one' := by change red 0-0=0;rw [map_zero,sub_zero]
  map_mul' g h := by
    change red (c (g*h))-(g.2*h.2).toAdd=(red (c g)-g.2.toAdd)+(red (c h)-h.2.toAdd)
    rw [cocycle,map_add,map_mul,linear_reduces,one_mul,toAdd_mul]
    abel

def translation : Multiplicative B →* G := SemidirectProduct.inl.prod 1

def p : G := translation (ofAdd 1)

def qUnit : U :=
  ⟨⟨2869771,4336,by decide,by decide⟩,Units.ext (show red (2869771:B)=1 by rw [map_ofNat];decide)⟩

def f : G := (⟨ofAdd 1,qUnit⟩,ofAdd 1)

theorem p_power (n : ℕ) : p^n=translation (ofAdd (n:B)) := by
  rw [p,←map_pow]
  apply congrArg translation
  apply Multiplicative.toAdd.injective
  simp [nsmul_eq_mul]

theorem moving (g : G) (hq : linear g=2869771) : g*p=p^2869771*g := by
  rw [p_power]
  apply Prod.ext
  · apply SemidirectProduct.ext
    · apply Multiplicative.toAdd.injective
      change c (g*p)=c (translation (ofAdd 2869771)*g)
      rw [cocycle,cocycle,hq]
      change c g+2869771*1=2869771+1*c g
      ring
    · change g.1.right*1=1*g.1.right
      rw [mul_one,one_mul]
  · change g.2*1=1*g.2
    rw [mul_one,one_mul]

/-- At one more power of 17, matched selector values can hide an actual change
of 289. Both transformations obey the q-power conjugation law for q=2,869,771. -/
theorem boundary :
    selector p=ofAdd 1 ∧ selector f=1 ∧ selector (p^289*f)=1 ∧
    f*p=p^2869771*f ∧ (p^289*f)*p=p^2869771*(p^289*f) ∧
    c p=c f ∧ c p≠c (p^289*f) ∧ c (p^289*f)=290 := by
  have tag : selector p=ofAdd 1 := by change ofAdd (red 1-0)=ofAdd 1;rw [map_one,sub_zero]
  have ftag : selector f=1 := by change ofAdd (red 1-1)=1;rw [map_one,sub_self];rfl
  have hshift : selector (p^289*f)=1 := by
    rw [map_mul,map_pow,tag,ftag,mul_one]
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow,toAdd_ofAdd,toAdd_one,nsmul_eq_mul,mul_one]
    exact ZMod.natCast_self 289
  have val : c (p^289*f)=290 := by
    rw [p_power,cocycle]
    change (289:B)+1*1=290
    decide
  have lin : linear (p^289*f)=2869771 := by
    rw [p_power]
    change (1:B)*2869771=2869771
    rw [one_mul]
  refine ⟨tag,ftag,hshift,moving f rfl,moving _ lin,rfl,?_,val⟩
  rw [val]
  exact (by decide : (1:B)≠290)

end New.Selmer.TamePrecisionControl
