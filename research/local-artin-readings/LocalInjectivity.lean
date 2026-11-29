import CyclicNorm
import FiniteCharacters
import TauCeti.NumberTheory.ClassFieldTheory.LocalExistence.Correspondence
import TauCeti.NumberTheory.LocalField.MultiplicativeGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

noncomputable section

namespace New.IsLocalArtin

open Function TauCeti TauCeti.ClassFieldTheory

/-- Over a characteristic-zero local field, the defining cyclic-class identity makes
any such Artin map injective. A finite character of the units cuts out a cyclic norm
quotient, realized by a finite Galois extension by local class field theory. -/
theorem injective {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω]
    [Algebra k Ω] [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [IsLocalGalois Γ k A]
    [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k]
    {F : kˣ →* TopologicalAbelianization Γ} (hF : IsLocalArtin Γ k A F) : Injective F := by
  intro x y eq
  apply div_eq_one.mp
  have hxy : F (x/y)=1 := by simp [eq]
  apply QZ.eq_one_of_finite_characters
  intro f hfin
  obtain ⟨V, abelian, norm_eq⟩ := localAbelianExistence f.ker
  let L := classField k V
  let e : Gal(L/k) ≃* kˣ ⧸ f.ker :=
    ((galClassFieldEquiv V).trans (localAbelianGaloisEquiv k abelian).symm).trans
      (QuotientGroup.quotientMulEquivOfEq norm_eq)
  let χ := (QuotientGroup.kerLift f).comp e.toMonoidHom
  obtain ⟨z, hz⟩ := hF.exists_norm_of_map_eq_one hxy L χ
    ((QuotientGroup.kerLift_injective f).comp e.injective)
  have mem : x/y ∈ localNormSubgroup k V :=
    (mem_localNormSubgroup_iff k).2 ⟨z,congrArg Units.val hz⟩
  exact (norm_eq ▸ mem : x/y ∈ f.ker)

end New.IsLocalArtin

namespace New.IsPlaceOver

open Function Valued

/-- The local Artin symbol in the abelianized decomposition group remembers a local
element exactly. The ambient number field places characteristic zero on its completion. -/
theorem localArtin_injective {Γ K : Type} [Group Γ] [TopologicalSpace Γ] [Field K] [NumberField K]
    [Algebra K Ω] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω] {A : ClosurePlace} {w : FinPlace K}
    (h : IsPlaceOver A w) : Injective (localArtin Γ A w) := by
  obtain ⟨p, prime, algebra, j, ⟨emb⟩⟩ := h.exists_isCompletionEmb Γ
  let localGalois := emb.toIsLocalGalois
  exact (h.isLocalArtin_localArtin emb).1.injective

end New.IsPlaceOver
