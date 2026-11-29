import Lib.ClassField.Local.ArtinMap

noncomputable section

namespace New.IsLocalArtin

open Function QZChar MulAction

variable {Γ k Ω : Type} [Group Γ] [TopologicalSpace Γ] [Field k] [Field Ω] [Algebra k Ω]
    [MulSemiringAction Γ Ω] {A : ValuationSubring Ω} [IsLocalGalois Γ k A]
    {F : kˣ →* TopologicalAbelianization Γ}

/-- A trivial symbol is a norm from every finite Galois extension whose automorphisms
are distinguished by a single character. The assertion refers to the ordinary field norm. -/
theorem exists_norm_of_map_eq_one (hF : IsLocalArtin Γ k A F) {x : kˣ} (hx : F x = 1)
    (L : Type) [Field L] [Algebra k L] [Module.Finite k L] [IsGalois k L]
    (f : Gal(L/k) →* Multiplicative QZ) (faithful : Injective f) :
    ∃ y : Lˣ, (Units.map (Algebra.norm k) y)=x := by
  let e : L →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra L Ω := e.toRingHom.toAlgebra
  let : IsScalarTower k L Ω := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  obtain ⟨ρ, hρ⟩ := exists_galois_restrict (Gal(L/k)) (K := k) Γ (L := k) (algebraMap L Ω)
    (fun g a ↦ by rw [←IsScalarTower.algebraMap_apply];exact smul_algebraMap g a)
  let ψ := f.comp ρ.toMonoidHom
  have continuousF : Continuous f := continuous_of_discreteTopology
  let χ : QZChar Γ := ⟨fun g ↦ (ψ g).toAdd, continuous_toAdd.comp (continuousF.comp (map_continuous ρ)), by simp⟩
  have kernel (g : Γ) : g ∈ ker χ ↔ ρ g = 1 := by
    change f (ρ g)=1 ↔ _
    rw [←map_one f,faithful.eq_iff]
  have fixed : fixingSubgroup Γ (Set.range (algebraMap L Ω))=ker χ := by
    ext g
    rw [mem_fixingSubgroup_iff,kernel]
    constructor
    · intro hg
      ext z
      apply (algebraMap L Ω).injective
      exact (hρ g z).trans (hg _ ⟨z,rfl⟩)
    · rintro eq _ ⟨z,rfl⟩
      rw [←hρ,eq,one_smul]
  let : IsClosed (ker χ : Set Γ) := isClosed_ker χ
  let : IsProGalois (ker χ) L Ω := IsProGalois.of_fixingSubgroup_eq (K:=k) fixed
  apply (cyclicClass_eq_zero_iff_norm (L:=L) (χ:=χ) x).1
  simpa [hx] using hF χ x

end New.IsLocalArtin
