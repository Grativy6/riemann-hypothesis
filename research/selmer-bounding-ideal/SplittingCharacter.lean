import ConcreteTester
import TauCeti.FieldTheory.GaloisGroups.Cubic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.Cyclotomic.Basic
import Lib.General.NumberTheory.ImaginaryQuadraticField
import Lib.ClassField.Global.CMSplittingCharacters

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open Polynomial TauCeti Module
open scoped Classical

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev E := QuadField 7
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

def cubic (K : Type*) [CommRing K] : Cubic K := ⟨1,0,-5,-5⟩
def form (K : Type*) [CommRing K] := (cubic K).toPoly

theorem monic (K : Type*) [CommRing K] : (form K).Monic := (cubic K).monic_of_a_eq_one rfl
theorem degree (K : Type*) [CommRing K] [Nontrivial K] : (form K).natDegree=3 :=
  Cubic.natDegree_of_a_ne_zero (P:=cubic K) one_ne_zero
theorem discriminant (K : Type*) [Field K] : (form K).discr=(-175:K) := by
  rw [form,Cubic.toPoly_discr (P:=cubic K) one_ne_zero]
  norm_num [cubic,Cubic.discr]

theorem rational_irreducible : Irreducible (form ℚ) := by
  have mon := monic ℤ
  have red : Irreducible ((form ℤ).map (Int.castRingHom (ZMod 2))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [mon.natDegree_map,degree];decide
    · intro x
      change ((form ℤ).map (Int.castRingHom (ZMod 2))).eval x ≠ 0
      simp [form,cubic,Cubic.toPoly,Polynomial.eval_add,Polynomial.eval_neg,Polynomial.eval_mul,
        Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_X]
      fin_cases x <;> decide
  have irr := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).1
    (Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) (form ℤ) mon red)
  simpa [form,cubic,Cubic.toPoly,map_ofNat] using irr

theorem quadratic_irreducible : Irreducible (form E) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [degree];decide
  · intro x hx
    have ev : aeval x (form ℚ)=0 := by
      simpa [IsRoot.def,form,cubic,Cubic.toPoly,eval_add,eval_mul,eval_pow,map_ofNat] using hx
    have eq := minpoly.eq_of_irreducible_of_monic rational_irreducible ev (monic ℚ)
    have small := minpoly.natDegree_le (A:=ℚ) (B:=E) x
    rw [←eq,degree,QuadField.finrank_eq_two] at small
    omega

theorem rational_label : HasGaloisLabel (form ℚ) (⟨1,by simp⟩ : TransitiveGroupIndex 3) := by
  apply (hasGaloisLabel_three_one_iff (by simp)).2
  refine ⟨rational_irreducible,degree _,?_⟩
  rw [discriminant]
  rintro ⟨x,h⟩
  nlinarith [mul_self_nonneg x]

theorem quadratic_label : HasGaloisLabel (form E) (⟨0,by simp⟩ : TransitiveGroupIndex 3) := by
  apply (hasGaloisLabel_three_zero_iff (by simp)).2
  refine ⟨quadratic_irreducible.separable,quadratic_irreducible,degree _,?_⟩
  rw [discriminant]
  refine ⟨5*QuadField.sqrtNegD 7,?_⟩
  have sq := QuadField.sqrtNegD_sq 7
  push_cast at sq
  linear_combination -25*sq

theorem rational_order : Nat.card (form ℚ).Gal=6 := by
  rw [rational_label.natCard_gal,natCard_referenceSubgroup_three_one]
theorem quadratic_order : Nat.card (form E).Gal=3 := by
  rw [quadratic_label.natCard_gal,natCard_referenceSubgroup_three_zero]

def xi : SourceRing := AdjoinRoot.root (secondPoly ℤ_[17])

theorem xi_poly : xi^2+xi+1=0 := by
  have h : AdjoinRoot.mk (secondPoly ℤ_[17]) (secondPoly ℤ_[17])=0 := AdjoinRoot.mk_self
  change AdjoinRoot.mk (secondPoly ℤ_[17]) (X^2+X+1)=0 at h
  rw [map_add,map_add,map_pow,AdjoinRoot.mk_X,map_one] at h
  exact h

theorem xi_primitive : IsPrimitiveRoot xi 3 := by
  have h3 : xi^3=1 := by linear_combination (xi-1)*xi_poly
  have hn : xi ≠ 1 := by intro h;have impossible := xi_poly;rw [h] at impossible;norm_num at impossible
  apply IsPrimitiveRoot.iff_orderOf.2
  exact ((Nat.dvd_prime (by decide : Nat.Prime 3)).1 (orderOf_dvd_of_pow_eq_one h3)).resolve_left
    (fun h ↦ hn (orderOf_eq_one_iff.1 h))

theorem root_count : Nat.card (rootsOfUnity 3 SourceRing)=3 :=
  card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mpr ⟨xi,xi_primitive⟩

private local instance : Fact (((form E).map (algebraMap E Ω)).Splits) :=
  ⟨IsAlgClosed.splits _⟩

def characterEquiv : (form E).Gal ≃* rootsOfUnity 3 SourceRing :=
  mulEquivOfPrimeCardEq quadratic_order root_count

/-- The character of the actual splitting field, in the explicit 17-adic coefficient
ring. Its finite quotient is obtained by restriction on the roots of the named cubic. -/
def character : Gal(Ω/E) →* SourceRing :=
  (Units.coeHom SourceRing).comp ((rootsOfUnity 3 SourceRing).subtype.comp
    (characterEquiv.toMonoidHom.comp (Gal.restrict (form E) Ω)))

theorem value_cube (g : Gal(Ω/E)) : character g ^ 3=1 := by
  let z := characterEquiv (Gal.restrict (form E) Ω g)
  exact congrArg Units.val (show (z.val)^3=1 from z.property)

theorem takes_xi : ∃ g : Gal(Ω/E), character g=xi := by
  let u := (xi_primitive.isUnit (by decide)).unit
  have cube : u^3=1 := Units.ext xi_primitive.pow_eq_one
  let t : rootsOfUnity 3 SourceRing := ⟨u,cube⟩
  obtain ⟨g,hg⟩ := (Gal.restrict_surjective (form E) Ω) (characterEquiv.symm t)
  refine ⟨g,?_⟩
  change ((characterEquiv (Gal.restrict (form E) Ω g)).val : SourceRing)=xi
  rw [hg,characterEquiv.apply_symm_apply]
  exact (xi_primitive.isUnit (by decide)).unit_spec

theorem kernel_iff_fixes_roots (g : Gal(Ω/E)) :
    character g=1 ↔ ∀ r : (form E).rootSet Ω, g r.val=r.val := by
  have kernel : character g=1 ↔ Gal.restrict (form E) Ω g=1 := by
    constructor
    · intro h
      apply characterEquiv.injective
      rw [map_one]
      exact Subtype.ext (Units.ext h)
    · intro h
      change ((characterEquiv (Gal.restrict (form E) Ω g)).val : SourceRing)=1
      rw [h,map_one];rfl
  rw [kernel]
  constructor
  · intro h r
    have eq := Gal.restrict_smul (p:=form E) g r
    rw [h,one_smul] at eq
    exact eq.symm
  · intro fixed
    apply Gal.galActionHom_injective (form E) Ω
    rw [map_one]
    apply Equiv.ext
    intro r
    apply Subtype.ext
    exact (Gal.restrict_smul (p:=form E) g r).trans (fixed r)

theorem locally_constant : IsLocallyConstant character := by
  apply character.isLocallyConstant_of_isOpen_ker
  have eq : (character.ker : Set (Gal(Ω/E))) =
      ⋂ r : (form E).rootSet Ω, (MulAction.stabilizer (Gal(Ω/E)) r.val : Set (Gal(Ω/E))) := by
    ext g
    simp only [Set.mem_iInter,SetLike.mem_coe,MonoidHom.mem_ker,MulAction.mem_stabilizer_iff]
    exact kernel_iff_fixes_roots g
  rw [eq]
  exact isOpen_iInter_of_finite (fun r ↦ IsProGalois.isOpen_stabilizer (Γ:=Gal(Ω/E)) r.val)

end New.Selmer.CriticalDepth.Seven
