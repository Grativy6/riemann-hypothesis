import ScalarDefect
import Lib.GaloisRep.Main.DivisibleSelmerModules

noncomputable section

namespace New.Selmer.DatumAudit

open Finset Matrix.Module Submodule IsLocalRing
open scoped Classical

variable {E σ O R n B : Type} [Field E] [EmbeddedNumberField E] [CommRing O] [CommRing R]
  [Fintype σ] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module R B] {q : ℕ}

/-- The coefficients on which every chosen coordinate satisfies its cyclic root equation. -/
def rootTorsion (R : Type) [CommRing R] (B : Type) [AddCommGroup B] [Module R B] {σ : Type}
    (q : ℕ) (x : σ → R) : Submodule R B :=
  ⨅ i, torsionBy R B ((1 + x i)^q - 1)

abbrev independent (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) :=
  ∀ i, ∃ g, ∀ j, (lam j g).toAdd = if j = i then 1 else 0

/-- The actual prime characters have the required independent inertia elements. -/
theorem independent_of_twistPolynomials {ℓ : ℕ} [ThePrime ℓ] [NumberField.IsCMField E]
    {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {ι κ : Type} {d : ι → Type}
    [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)] {A : CoeffRing ℓ}
    {T : ∀ i, SelmerDatum ℓ S₀ g₀ A.val (d i)} {Y : κ → StickelbergerSystem ℓ S₀ g₀}
    {s₀ N : ℕ} {r : ℚ≥0} (X : TwistPolynomials T Y s₀ r N) : independent X.primeChar := by
  classical
  intro v
  obtain ⟨g, ⟨w, rfl, C, hC, hg⟩, hone⟩ := X.exists_eq_ofAdd_one v
  refine ⟨g, fun u ↦ ?_⟩
  by_cases he : u = v
  · subst u
    simp [hone]
  · have hother : X.primeChar u g = 1 := by
      refine (X.isFromU1_primeChar u).eq_one_of_mem_inertiaAbove _ ⟨v.val, ?_, C, hC, hg⟩
      have hstar : star v.val ≠ u.val :=
        (ne_of_mem_of_not_mem u.property (X.auxiliary v.val v.property).2.2.1).symm
      simp [Set.conjClosure, Subtype.coe_ne_coe.2 (Ne.symm he), hstar]
    simp [hother, he]

variable (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod q)) (x : σ → R) (e : O →+* R)
  (ρ : Gal(Ω/E) →* Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n R))

theorem value_mem_rootTorsion (hq : 1 < q) (hind : independent lam)
    {c : Gal(Ω/E) → n → B} (hc : c ∈ selmerModule (pointTwist lam x e ρ) S L B)
    (g : Gal(Ω/E)) (k : n) : c g k ∈ rootTorsion R B q x := by
  apply (Submodule.mem_iInf _).2
  intro i
  obtain ⟨t, ht⟩ := hind i
  exact congrFun (root_defect_annihilates lam x e ρ hq i ht (mem_selmerModule_iff.1 hc).1 g) k

/-- Corestricting the coefficients to the root-equation torsion loses no Selmer cocycles. -/
def rootTorsionEquiv (hq : 1 < q) (hind : independent lam) :
    selmerModule (pointTwist lam x e ρ) S L (rootTorsion R B q x) ≃ₗ[R]
      selmerModule (pointTwist lam x e ρ) S L B := by
  let U := rootTorsion R B q x
  refine LinearEquiv.ofBijective (selmerModuleMapOfInjective _ S L U.subtype_injective) ⟨?_, ?_⟩
  · exact selmerModuleMapOfInjective_injective _ S L U.subtype_injective
  · intro c
    let z (g : Gal(Ω/E)) (k : n) : U := ⟨c.val g k,
      value_mem_rootTorsion lam x e ρ S L hq hind c.property g k⟩
    have hz : z ∈ selmerModule (pointTwist lam x e ρ) S L U :=
      (comp_mem_selmerModule_iff _ S L U.subtype_injective).1 c.property
    exact ⟨⟨z,hz⟩, rfl⟩

/-- If one coordinate has nonzero residue then its root-equation defect is a unit. -/
theorem unit_defect_off_origin {A : Type*} [CommRing A] [IsLocalRing A] {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField A) p] (N : ℕ) {u : A} (hu : u ∉ maximalIdeal A) :
    IsUnit ((1 + u)^(p^N) - 1) := by
  refine (residue_ne_zero_iff_isUnit _).1 ?_
  have hnon : residue A u ≠ 0 := fun h ↦ hu ((residue_eq_zero_iff _).1 h)
  simpa [map_sub, map_pow, map_add, add_pow_char_pow] using pow_ne_zero (p^N) hnon

end New.Selmer.DatumAudit
