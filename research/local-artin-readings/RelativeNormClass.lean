import TauCeti.RingTheory.Ideal.Norm.Galois
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.Tactic

noncomputable section

namespace New.Selmer.ClassTransfer

open Ideal
open scoped Pointwise nonZeroDivisors Classical

variable {R S G : Type*} [CommRing R] [IsDedekindDomain R] [CommRing S] [IsDedekindDomain S]
    [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]
    [Group G] [Fintype G] [MulSemiringAction G S] [IsGaloisGroup G R S]

/-- The relative norm over a principal base pulls back to a principal product of
all conjugate ideals. This is the class-group relation required in each subfield. -/
theorem conjugate_product_principal [IsPrincipalIdealRing R] (I : Ideal S) :
    Submodule.IsPrincipal (∏ g : G, g • I) := by
  rw [Ideal.prod_smul_eq_map_relNorm R G]
  obtain ⟨x,hx⟩ := (IsPrincipalIdealRing.principal (Ideal.relNorm R I)).principal
  rw [hx,Ideal.map_span,Set.image_singleton]
  exact ⟨_,rfl⟩

/-- A table of the six classes can be used without choosing an action on a
presentation of the class group. Each transposition inverts every table entry. -/
theorem cube_of_class_table {H B : Type*} [Group H] [CommGroup B] (s t : H) (c : H → B)
    (hs : ∀ g, c (s*g)=(c g)⁻¹) (ht : ∀ g, c (t*g)=(c g)⁻¹)
    (norm : c 1*c (s*t)*c ((s*t)^2)=1) : (c 1)^3=1 := by
  have preserves (g) : c ((s*t)*g)=c g := by rw [mul_assoc,hs,ht,inv_inv]
  have once : c (s*t)=c 1 := by simpa using preserves 1
  simpa only [pow_two,preserves,once,pow_succ,pow_zero,one_mul] using norm

end New.Selmer.ClassTransfer
