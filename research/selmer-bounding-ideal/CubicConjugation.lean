import LocalSplitting
import Mathlib.GroupTheory.Perm.Cycle.Type

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open Polynomial TauCeti
open scoped Classical Pointwise
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra
private local instance : Fact (((form E).map (algebraMap E Ω)).Splits) := ⟨IsAlgClosed.splits _⟩

private def bar (r : Roots) : Roots := by
  refine ⟨cmConj r.val,(mem_rootSet_of_ne (monic E).ne_zero).2 ?_⟩
  have zero := congrArg cmConj (root_equation r)
  simpa [form,cubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat] using zero

def barPerm : Equiv.Perm Roots where
  toFun := bar
  invFun := bar
  left_inv r := Subtype.ext (cmConj_cmConj r.val)
  right_inv r := Subtype.ext (cmConj_cmConj r.val)

private def numberRoots : Roots ≃ Fin (form E).natDegree :=
  (Polynomial.nonempty_rootSet_equiv_fin quadratic_irreducible.separable (IsAlgClosed.splits _)).some

/-- Complex conjugation is not the identity on the three roots. The product of their
differences squares to −175 and is one of the two conjugates of 5√−7. -/
theorem bar_nontrivial : barPerm ≠ 1 := by
  intro trivial
  have fixed (y : Roots) : cmConj y.val=y.val := congrArg Subtype.val (DFunLike.congr_fun trivial y)
  let d := TauCeti.discrSqrt numberRoots.symm
  have ds : d^2=(-175:Ω) := by simpa [d,discriminant,map_ofNat] using (monic E).discrSqrt_sq numberRoots.symm
  have fd : cmConj d=d := by
    simp only [d,TauCeti.discrSqrt_def,map_prod,map_sub,fixed]
  let z := algebraMap E Ω (5*QuadField.sqrtNegD 7)
  have zs : z^2=(-175:Ω) := by
    have base : (5*QuadField.sqrtNegD 7)^2=(-175:E) := by
      have h := QuadField.sqrtNegD_sq 7
      push_cast at h
      linear_combination 25*h
    simpa [z,map_ofNat] using congrArg (algebraMap E Ω) base
  have sign : cmConj z= -z := by simp [z,cmConj_algebraMap,map_ofNat]
  have cases := sq_eq_sq_iff_eq_or_eq_neg.1 (ds.trans zs.symm)
  have dz : d ≠ 0 := by rintro h; rw [h] at ds; norm_num at ds
  apply dz
  have neg : d = -d := by
    rcases cases with eq | eq
    · simpa [eq,sign] using fd.symm
    · simpa [eq,sign] using fd.symm
  have collapsed : (2:Ω)*d=0 := by linear_combination neg
  exact (mul_eq_zero.1 collapsed).resolve_left (by norm_num)

private theorem inverse_by_involution :
    ∀ (τ σ : Equiv.Perm (Fin 3)), τ^2=1 → τ≠1 → σ^3=1 → τ*σ*τ⁻¹=σ⁻¹ := by decide

private def permutation (g : Gal(Ω/E)) : Equiv.Perm Roots :=
  Gal.galActionHom (form E) Ω (Gal.restrict (form E) Ω g)

theorem conjugate_inverse (g : Gal(Ω/E)) :
    character ((conjGal g)⁻¹) = character g := by
  let e := numberRoots.trans (finCongr (degree E))
  have τ₂ : barPerm^2=1 := by ext r; exact cmConj_cmConj r.val
  have σ₃ : (permutation g)^3=1 := by
    have h3 : Gal.restrict (form E) Ω g ^ 3=1 := by rw [←quadratic_order];exact pow_card_eq_one'
    exact (map_pow (Gal.galActionHom (form E) Ω) _ 3).symm.trans ((congrArg _ h3).trans (map_one _))
  have law : barPerm*(permutation g)*barPerm⁻¹=(permutation g)⁻¹ := by
    apply e.permCongrHom.injective
    simp only [map_mul,map_inv]
    apply inverse_by_involution
    · rw [←map_pow,τ₂,map_one]
    · exact fun h ↦ bar_nontrivial (e.permCongrHom.injective (h.trans (map_one e.permCongrHom).symm))
    · rw [←map_pow,σ₃,map_one]
  have conj : permutation (conjGal g) = barPerm*(permutation g)*barPerm⁻¹ := by
    apply Equiv.ext
    intro r
    apply Subtype.ext
    change (Gal.restrict (form E) Ω (conjGal g) • r).val =
      cmConj ((Gal.restrict (form E) Ω g • bar r).val)
    rw [Gal.restrict_smul,Gal.restrict_smul]
    exact (cmConj_cmConj _).symm.trans (congrArg cmConj (cmConj_conjGal_smul g r.val))
  have restricted : Gal.restrict (form E) Ω (conjGal g)=(Gal.restrict (form E) Ω g)⁻¹ :=
    (Gal.galActionHom_injective _ _) (by simpa [permutation] using conj.trans law)
  change ((characterEquiv (Gal.restrict (form E) Ω ((conjGal g)⁻¹))).val : SourceRing) = _
  rw [map_inv,restricted,inv_inv]
  rfl

end New.Selmer.CriticalDepth.Seven
