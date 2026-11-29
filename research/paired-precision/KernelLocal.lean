import BothPrimes
import Mathlib.Algebra.Algebra.Hom.Rat

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function Filter NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField Topology New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

/-- The two conjugate choices cover every base place over a supported rational prime. -/
theorem quadratic_pair {q : ℕ} [Fact q.Prime] {v w : FinPlace E}
    (hv : v ∈ placesDividing E q) (hw : w ∈ placesDividing E q) : w=v ∨ w=star v := by
  have below (u : FinPlace E) (h : u ∈ placesDividing E q) : u.below ℚ=ratPlace (Fact.out : q.Prime) := by
    have hA := u.isPlaceOver_placeOver
    exact hA.isPlaceOver_below.unique (isPlaceOver_ratPlace_of_valuation_lt_one Fact.out
      (hA.valuation_natCast_lt_one_iff.2 h))
  let bar : Gal(E/ℚ) := (starRingAut : E ≃+* E).toRatAlgEquiv
  have ne : bar≠1 := by
    intro eq
    apply IsCMField.complexConj_ne_one E
    ext x
    exact congrArg (fun y : E ↦ (y : ℂ)) (DFunLike.congr_fun eq x)
  obtain ⟨g,eq⟩ := FinPlace.exists_gal_comap_eq (K:=ℚ) ((below v hv).trans (below w hw).symm)
  rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℚ E ne g with rfl|rfl
  · exact Or.inl eq.symm
  · exact Or.inr eq.symm

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
  (rho : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
  {z : Gal(Ω/E) → Level O} (mem : (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T)

include rho mem in
theorem scalar_law (g h : Gal(Ω/E)) :
    z (g*h)=z g+((reduce O).comp e) (character g)*z h := by
  have eq := congrFun ((mem_selmerModule_iff.1 mem).1 g h) ()
  rw [rho,DatumAudit.lineRep_scalar,smul_assoc,one_smul] at eq
  exact eq

def restricted : character.ker →* Multiplicative (Level O) where
  toFun h := ofAdd (z h.val)
  map_one' := by
    apply toAdd.injective
    simpa using (scalar_law T e rho mem 1 1)
  map_mul' g h := by
    apply toAdd.injective
    simpa [show character g.val=1 from g.property] using scalar_law T e rho mem g.val h.val

include mem in
theorem at_normalizer : z T.γ=0 := by
  have eq := mem_obeying.1 (mem_selmerModule_iff.1 mem).2.2.1 (Finsupp.single T.γ 1)
    (by simp [SelmerDatum.classRelations])
  simpa using congrFun eq ()

theorem normalized_restriction : Normalized ((reduce O).comp e) T.γ (restricted T e rho mem) z :=
  ⟨scalar_law T e rho mem,at_normalizer T mem,fun _ ↦ rfl⟩

theorem continuous_restriction [TopologicalSpace (Multiplicative (Level O))]
    [DiscreteTopology (Multiplicative (Level O))] : Continuous (restricted T e rho mem) := by
  have lc := (mem_selmerModule_iff.1 mem).2.2.2
  exact (IsLocallyConstant.iff_continuous _).1
    ((lc.comp (fun v ↦ ofAdd (v ()))).comp_continuous continuous_subtypeVal)

include rho mem in
theorem zero_via_conjugation (g : Gal(Ω/E)) (h : character.ker)
    (quiet : z (g*h.val*g⁻¹)=0) : z h.val=0 := by
  let r := (reduce O).comp e
  have eq := NormalizedReturn.conjugation_necessary character r.toMonoidHom (restricted T e rho mem) z
    (scalar_law T e rho mem) (fun _ ↦ rfl) g h
  change z (g*h.val*g⁻¹)=r (character g)*z h.val at eq
  have unit : IsUnit (r (character g)) := isUnit_iff_exists_inv.2 ⟨r (character g⁻¹),by
    rw [←map_mul,←map_mul,mul_inv_cancel,map_one,map_one]⟩
  exact unit.mul_right_injective (eq.symm.trans (quiet.trans (mul_zero _).symm))

include mem in
theorem strict_at_chosen (strict : ∀ w, T.Z w=⊥) (v : placesDividing E 17)
    (g : decompGroup Gal(Ω/E) (placeOver v.val)) : z g.val=0 := by
  have localMem : (fun g (_ : Unit) ↦ z g) ∈ obeying T.localRelations (Level O) :=
    mem_obeying.2 fun l hl ↦ mem_obeying.1 (mem_selmerModule_iff.1 mem).2.2.1 l (Or.inl hl)
  have atV := T.mem_obeying_localRelations_iff.1 localMem v
  have rel : Finsupp.single g (1 : Matrix Unit Unit O.val) ∈ relationsOn (T.Z v) := by
    rw [strict]
    intro c hc
    have zero : c=0 := (Submodule.mem_bot O.val).1 hc
    simp [zero]
  have eq := mem_obeying.1 atV _ rel
  simpa using congrFun eq ()

include rho mem in
theorem strict_kernel (strict : ∀ w, T.Z w=⊥) {P : ClosurePlace} {v : FinPlace E}
    (atP : IsPlaceOver P v) (above : v ∈ placesDividing E 17)
    (h : character.ker) (hg : h.val ∈ decompGroup Gal(Ω/E) P) : z h.val=0 := by
  obtain ⟨g,shift⟩ := atP.exists_smul Gal(Ω/E) v.isPlaceOver_placeOver
  have moved : g*h.val*g⁻¹ ∈ decompGroup Gal(Ω/E) (placeOver v) := shift ▸ conj_mem_decompGroup_smul (g:=g) hg
  exact zero_via_conjugation T e rho mem g h (strict_at_chosen T mem strict ⟨v,above⟩ ⟨_,moved⟩)

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
