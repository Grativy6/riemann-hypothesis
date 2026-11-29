import IndividualReadings
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Site

open New.Selmer.CriticalDepth.Seven
open Function IsDedekindDomain NumberField Polynomial Module Valued
open scoped Classical NumberField AdicCompletionExtension

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

variable (s : Site)

private local instance baseAlgebra : Algebra ℚ s.Base :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ s.basePlace

/-- Reordering the three distinct global roots determines the entire embedding. -/
theorem embedding_comp (order : Equiv.Perm (Fin 3)) (σ : G) :
    (s.embedding order).comp σ.toAlgHom = s.embedding ((permEquiv σ).trans order) := by
  apply AlgHom.ext_of_adjoin_eq_top (IsSplittingField.adjoin_rootSet F (form ℚ))
  intro a ha
  let i := numberRoots (⟨a,ha⟩ : Root)
  have same : (numberRoots.symm i).val=a := congrArg Subtype.val (numberRoots.symm_apply_apply _)
  rw [← same]
  change s.embedding order (σ (numberRoots.symm i).val) = _
  rw [apply_root,embedding_spec,embedding_spec]
  rfl

/-- The field embedding applied to a finite adele, before restriction to its units. -/
def readAdele (e : F →ₐ[ℚ] ℚ_[s.q]) : 𝔸f F →+* ℚ_[s.q] :=
  (s.blockMap e).comp (RingHom.pi (fun w : s.Above ↦ evalAt w.val))

theorem readAdele_diagonal (e : F →ₐ[ℚ] ℚ_[s.q]) (a : F) : s.readAdele e (a : 𝔸f F)=e a :=
  s.block_diagonal e a

@[fun_prop] theorem continuous_readAdele (e : F →ₐ[ℚ] ℚ_[s.q]) : Continuous (s.readAdele e) := by
  let (w : s.Above) : ContinuousSMul s.Base (LocField w.val) := by
    apply continuousSMul_of_algebraMap
    exact HeightOneSpectrum.continuous_adicCompletionExtension ℚ F s.basePlace w.val
  let := isModuleTopologyOfFiniteDimensional (𝕜 := s.Base) (E := ∀ w : s.Above, LocField w.val)
  have lin : Continuous (s.linearRead e) :=
    IsModuleTopology.continuous_of_linearMap (s.linearRead e).toLinearMap
  exact (Padic.adicCompletionEquiv ℤ s.prime).symm.continuous.comp
    (lin.comp (continuous_pi fun w : s.Above ↦ continuous_evalAt w.val))

/-- On all finite ideles, moving the idele by the same global field automorphism
is equivalent to precomposing the embedding. -/
theorem input_automorphism (e : F →ₐ[ℚ] ℚ_[s.q]) (σ : G) (x : (𝔸f F)ˣ) :
    s.input e (x.map (adeleMap σ.toRingHom).toMonoidHom) = s.input (e.comp σ.toAlgHom) x := by
  apply Units.ext
  have eq : ∀ y : 𝔸f F, s.readAdele e (adeleMap σ.toRingHom y)=s.readAdele (e.comp σ.toAlgHom) y := by
    apply denseRange_algebraMap_finAdele.eq
    · intro a
      rw [adeleMap_algebraMap,readAdele_diagonal,readAdele_diagonal]
      rfl
  exact eq x.val

end New.Selmer.ClassTransfer.Sextic.Ray.Site
