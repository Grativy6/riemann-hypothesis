import Lib.ClassField.Global.ExistenceTheorem
import RankOneLocal

noncomputable section

namespace New.Selmer.DatumAudit

open Finset Filter NumberField Subgroup
open scoped Classical

/-- Class number prime to p rules out every everywhere-unramified additive p-character on
the absolute Galois group of a totally complex number field. -/
theorem unramified_additive_zero {F K Γ : Type} [Field F] [EmbeddedNumberField F]
    [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ F Ω]
    [IsTotallyComplex F] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (coprime : ¬ p ∣ classNumber F) {x : Γ → K}
    (hx : OddPart.IsUnramifiedTorsionHom (∅ : Set (FinPlace F)) p x) : x = 0 := by
  have empty : idelesPowAt (∅ : Set (FinPlace F)) p = ⊤ := by simp [idelesPowAt]
  obtain ⟨ι, _, points, n, -, divs, detect⟩ :=
    OddPart.exists_detecting_points_hom Γ (∅ : Set (FinPlace F)) p (by simp)
  rw [empty, Subgroup.index_top, mul_one] at divs
  apply (detect hx).2
  intro i
  have dn : n i ∣ classNumber F := (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans divs
  have nonzero : (n i : K) ≠ 0 := fun h ↦ coprime (((CharP.cast_eq_zero_iff K p _).1 h).trans dn)
  exact (mul_eq_zero.1 (by simpa only [nsmul_eq_mul] using (detect hx).1 i)).resolve_left nonzero

/-- Once the cocycle vanishes on the kernel, the scalar quotient is abelian. Evaluating on
the two orders of a product with the normalising element forces the cocycle to vanish. -/
theorem normalized_zero_of_kernel {G K : Type} [Group G] [Field K] (θ : G →* K) (c : G → K)
    (hc : ∀ g h, c (g*h) = c g + θ g * c h) {γ : G} (hne : θ γ ≠ 1) (norm : c γ = 0)
    (kernel : ∀ h, θ h = 1 → c h = 0) : c = 0 := by
  funext g
  let a := g*γ
  let b := γ*g
  have same : θ a = θ b := by simp [a,b,mul_comm]
  have inker : θ (a*b⁻¹) = 1 := by rw [map_mul,same,← map_mul,mul_inv_cancel,map_one]
  have equal : c a = c b := calc
    c a = c ((a*b⁻¹)*b) := by simp
    _ = c b := by rw [hc,kernel _ inker,inker,zero_add,one_mul]
  change c (g*γ) = c (γ*g) at equal
  rw [hc,hc,norm,mul_zero,add_zero,zero_add] at equal
  have diff : (θ γ - 1)*c g = 0 := by rw [sub_mul,one_mul,equal.symm,sub_self]
  exact (mul_eq_zero.1 diff).resolve_left (sub_ne_zero.2 hne)

/-- The arithmetic certificate for a normalized scalar cocycle only requires unramified
restriction to its character field, together with the class-number condition. -/
theorem normalized_zero_from_cover {E F K Γ : Type} [Field E] [EmbeddedNumberField E]
    [Field F] [EmbeddedNumberField F] [IsTotallyComplex F] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ F Ω]
    (θ : Gal(Ω/E) →* K) (r : Γ →* Gal(Ω/E)) (cover : r.range = θ.ker) (cont : Continuous r)
    (coprime : ¬ p ∣ classNumber F) (c : Gal(Ω/E) → K)
    (hc : ∀ g h, c (g*h) = c g + θ g * c h) (lc : IsLocallyConstant c)
    {γ : Gal(Ω/E)} (hne : θ γ ≠ 1) (norm : c γ = 0)
    (unram : ∀ v : FinPlace F, ∀ g ∈ inertiaGroup Γ (placeOver v), c (r g) = 0) : c = 0 := by
  have trivial (g : Γ) : θ (r g) = 1 := by
    change r g ∈ θ.ker
    rw [← cover]
    exact ⟨g,rfl⟩
  have hx : OddPart.IsUnramifiedTorsionHom (∅ : Set (FinPlace F)) p (c ∘ r) := {
    isLocallyConstant := lc.comp_continuous cont
    map_mul := fun g h ↦ by simp [map_mul,hc,trivial]
    nsmul_eq_zero := fun g ↦ by rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p p).2 dvd_rfl, zero_mul]
    unramified := fun v _ ↦ unram v }
  have vanish := unramified_additive_zero coprime hx
  refine normalized_zero_of_kernel θ c hc hne norm ?_
  intro g hg
  have mem : g ∈ r.range := cover.symm ▸ (show g ∈ θ.ker from hg)
  obtain ⟨s,rfl⟩ := mem
  exact congrFun vanish s

end New.Selmer.DatumAudit
