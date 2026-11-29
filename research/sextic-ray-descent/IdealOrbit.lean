import RelativeNormClass
import Mathlib.FieldTheory.Galois.IsGaloisGroup

noncomputable section

namespace New.Selmer.ClassTransfer

open Ideal Finset
open scoped Pointwise nonZeroDivisors Classical

variable {T U : Type*} [CommRing T] [IsDedekindDomain T] [Group U] [MulSemiringAction U T]

/-- A conjugate of a nonzero integral ideal, still in the monoid on which mk0 is defined. -/
def conjugateIdeal (g : U) (I : (Ideal T)⁰) : (Ideal T)⁰ := by
  refine ⟨g • (I:Ideal T),mem_nonZeroDivisors_iff_ne_zero.2 ?_⟩
  intro zero
  apply (mem_nonZeroDivisors_iff_ne_zero.1 I.2)
  simpa [Ideal.zero_eq_bot] using congrArg (fun J : Ideal T ↦ g⁻¹ • J) zero

@[simp] theorem conjugateIdeal_one (I : (Ideal T)⁰) : conjugateIdeal (1:U) I=I :=
  Subtype.ext (one_smul _ _)
theorem conjugateIdeal_mul (g h : U) (I : (Ideal T)⁰) :
    conjugateIdeal (g*h) I=conjugateIdeal g (conjugateIdeal h I) := Subtype.ext (mul_smul _ _ _)

theorem conjugate_class_product {R : Type*} [CommRing R] [IsDedekindDomain R] [IsPrincipalIdealRing R]
    [Algebra R T] [Module.Finite R T] [Module.IsTorsionFree R T] [Fintype U] [IsGaloisGroup U R T]
    (I : (Ideal T)⁰) : (∏ g : U, ClassGroup.mk0 (conjugateIdeal g I))=1 := by
  rw [←map_prod]
  apply (ClassGroup.mk0_eq_one_iff (∏ g : U, conjugateIdeal g I).property).2
  simpa [Submonoid.coe_finsetProd,conjugateIdeal] using
    (conjugate_product_principal (R:=R) (G:=U) (I:Ideal T))

section Products
variable {H B : Type*} [Group H] [Fintype H] [CommMonoid B]

theorem product_two (card : Nat.card H=2) (s : H) (ne : s≠1) (f : H → B) :
    (∏ g, f g)=f 1 * f s := by
  have all : ({1,s}:Finset H)=univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [ne.symm,←Nat.card_eq_fintype_card] using card.le
  rw [←all]
  simp [ne.symm]

theorem product_three (card : Nat.card H=3) (r : H) (ne : r≠1) (sq : r^2≠1) (f : H → B) :
    (∏ g, f g)=f 1 * f r * f (r^2) := by
  have distinct : r^2≠r := by
    intro eq
    apply ne
    exact mul_left_cancel (a:=r) (by simpa [pow_two] using eq : r*r=r*1)
  have all : ({1,r,r^2}:Finset H)=univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simpa [ne.symm,sq.symm,distinct.symm,←Nat.card_eq_fintype_card] using card.le
  rw [←all]
  simp [ne.symm,sq.symm,distinct.symm,mul_assoc]

end Products
end New.Selmer.ClassTransfer
