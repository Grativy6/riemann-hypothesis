import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace New.Selmer.CriticalDepth.At103

open Equiv Matrix
open scoped Matrix

abbrev R := ZMod 289

def shift (t : R) : Equiv.Perm R :=
  ⟨fun x ↦ x+t,fun x ↦ x-t,by intro x;simp,by intro x;simp⟩

def frob : Equiv.Perm R :=
  ⟨fun x ↦ 103*x,fun x ↦ 188*x,
    by intro x;change 188*(103*x)=x;rw [← mul_assoc,show (188:R)*103=1 by decide,one_mul],
    by intro x;change 103*(188*x)=x;rw [← mul_assoc,show (103:R)*188=1 by decide,one_mul]⟩

theorem shift_pow (t : R) (n : ℕ) (x : R) : ((shift t)^n) x = x+n*t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,ih]
    change (x+n*t)+t=x+((n+1:ℕ):R)*t
    push_cast
    ring

theorem full_order : orderOf (shift 1)=289 := by
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    ext x
    rw [shift_pow]
    change x+(289:R)*1=x
    rw [show (289:R)=0 by decide,zero_mul,add_zero]
  · have at0 := DFunLike.congr_fun (pow_orderOf_eq_one (shift (1:R))) 0
    rw [shift_pow] at at0
    exact (ZMod.natCast_eq_zero_iff _ _).1 (by simpa using at0)

theorem selected_order : orderOf (shift 17)=17 := by
  have power : (shift 1)^17=shift 17 := by ext x;rw [shift_pow];change x+17*1=x+17;ring
  rw [← power,orderOf_pow,full_order]
  decide

theorem two_readings :
    Commute frob (shift 17) ∧ ¬Commute frob (shift 1) ∧
      103 ≡ 1 [MOD orderOf (shift 17)] ∧ ¬103 ≡ 1 [MOD orderOf (shift 1)] := by
  rw [selected_order,full_order]
  refine ⟨?_,?_,by decide,by decide⟩
  · apply Equiv.ext
    intro x
    change 103*(x+17)=103*x+17
    rw [mul_add,show (103:R)*17=17 by decide]
  · intro commute
    have e := DFunLike.congr_fun commute.eq 0
    change (103:R)*(0+1)=103*0+1 at e
    exact (by decide : (103:R)≠1) (by simpa using e)

theorem tame_law : frob * shift 1 * frob⁻¹ = (shift 1)^103 := by
  ext x
  rw [shift_pow]
  change 103*(188*x+1)=x+103*1
  rw [mul_add,← mul_assoc,show (103:R)*188=1 by decide,one_mul]

def shear (t : R) : Matrix (Fin 2) (Fin 2) R := !![1,t;0,1]

theorem shear_add (a b : R) : shear (a+b)=shear a*shear b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear,Matrix.mul_apply,Fin.sum_univ_two,add_comm]

theorem genuinely_nonscalar : ∀ a : R, shear 1 ≠ a • 1 := by
  intro a eq
  have off := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 1) eq
  exact (by decide : (1:R) ≠ 0) (by simpa [shear,Matrix.one_apply] using off)

end New.Selmer.CriticalDepth.At103
