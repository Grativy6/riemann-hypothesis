import CubicClassGroup
import AtFive

noncomputable section

namespace New.Selmer.ClassTransfer.Sextic

open Polynomial Module Function NumberField
open New.Selmer.CriticalDepth.Seven
open scoped Classical

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
scoped instance fieldEmbedding : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

/-- The field generated inside the project's algebraic closure by the three actual
roots over the quadratic base. -/
abbrev F := IntermediateField.adjoin E ((form E).rootSet Ω)

scoped instance splitsOverE : IsSplittingField E F (form E) :=
  IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
scoped instance finiteOverE : FiniteDimensional E F := IsSplittingField.finiteDimensional _ (form E)
scoped instance galoisOverE : IsGalois E F := IsGalois.of_separable_splitting_field quadratic_irreducible.separable
scoped instance numberField : NumberField F where
  to_charZero := inferInstance
  to_finiteDimensional := Module.Finite.trans E F

theorem degree_over_quadratic : finrank E F=3 := by
  let e := IsSplittingField.algEquiv F (form E)
  let : IsGalois E (form E).SplittingField := IsGalois.of_separable_splitting_field quadratic_irreducible.separable
  exact e.toLinearEquiv.finrank_eq.trans ((IsGalois.card_aut_eq_finrank E _).symm.trans quadratic_order)

theorem degree_over_rational : finrank ℚ F=6 := by
  rw [←finrank_mul_finrank ℚ E F,QuadField.finrank_eq_two,degree_over_quadratic]

theorem rational_splits : ((form ℚ).map (algebraMap ℚ F)).Splits := by
  have eq : (form ℚ).map (algebraMap ℚ F)=(form E).map (algebraMap E F) := by
    simp [form,cubic,Cubic.toPoly,map_ofNat]
  rw [eq]
  exact IsSplittingField.splits F (form E)

/-- The rational splitting field embeds in this field. Both have degree six, so the
embedding is onto. This identifies the two actual root constructions. -/
def rationalEquiv : (form ℚ).SplittingField ≃ₐ[ℚ] F := by
  let f := IsSplittingField.lift (form ℚ).SplittingField (form ℚ) rational_splits
  let : IsGalois ℚ (form ℚ).SplittingField := IsGalois.of_separable_splitting_field rational_irreducible.separable
  have dim : finrank ℚ (form ℚ).SplittingField=finrank ℚ F :=
    ((IsGalois.card_aut_eq_finrank ℚ _).symm.trans rational_order).trans degree_over_rational.symm
  exact AlgEquiv.ofBijective f ⟨f.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim (f:=f.toLinearMap)).1 f.injective⟩

scoped instance splitsOverQ : IsSplittingField ℚ F (form ℚ) :=
  IsSplittingField.of_algEquiv F (form ℚ) rationalEquiv
scoped instance galoisOverQ : IsGalois ℚ F := IsGalois.of_separable_splitting_field rational_irreducible.separable
scoped instance factSplits : Fact (((form ℚ).map (algebraMap ℚ F)).Splits) := ⟨rational_splits⟩

abbrev Root := (form ℚ).rootSet F
abbrev G := Gal(F/ℚ)
abbrev H := Gal(F/E)

def numberRoots : Root ≃ Fin 3 :=
  (Polynomial.nonempty_rootSet_equiv_fin rational_irreducible.separable rational_splits).some.trans (finCongr (degree ℚ))

def permHom : G →* Equiv.Perm (Fin 3) := numberRoots.permCongrHom.toMonoidHom.comp
  ((Gal.galActionHom (form ℚ) F).comp (Gal.restrict (form ℚ) F))

theorem restrict_injective : Injective (Gal.restrict (form ℚ) F) := by
  have sizes : Nat.card G=Nat.card (form ℚ).Gal :=
    ((IsGalois.card_aut_eq_finrank ℚ F).trans degree_over_rational).trans rational_order.symm
  exact ((Nat.bijective_iff_surjective_and_card _).2 ⟨Gal.restrict_surjective _ _,sizes⟩).1

theorem perm_bijective : Bijective permHom := by
  apply (Nat.bijective_iff_injective_and_card _).2
  refine ⟨numberRoots.permCongrHom.injective.comp ((Gal.galActionHom_injective _ _).comp restrict_injective),?_⟩
  rw [IsGalois.card_aut_eq_finrank,degree_over_rational]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_perm, Nat.factorial]

def permEquiv : G ≃* Equiv.Perm (Fin 3) := MulEquiv.ofBijective permHom perm_bijective

theorem fixed_root {σ : G} {i : Fin 3} (fixed : permHom σ i=i) :
    σ (numberRoots.symm i).val = (numberRoots.symm i).val := by
  have fr : Gal.galActionHom (form ℚ) F (Gal.restrict (form ℚ) F σ) (numberRoots.symm i) = numberRoots.symm i := by
    apply numberRoots.injective
    simpa [permHom,Equiv.permCongrHom,Equiv.permCongr_apply] using fixed
  exact (Gal.galActionHom_restrict _ _ σ (numberRoots.symm i)).symm.trans (congrArg Subtype.val fr)

end New.Selmer.ClassTransfer.Sextic
