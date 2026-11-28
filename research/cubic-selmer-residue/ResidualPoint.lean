import ScalarDefect

noncomputable section

namespace New.Selmer.DatumAudit

open Finset MvPolynomial Matrix.Module
open scoped Classical

/-- Over a field, one nonzero cocycle value forces the scalar factor to multiply
correctly. If each p-power group input has weight one in characteristic p, the factor
is identically one. No independence of the coordinate characters is used. -/
theorem scalar_one_of_residual_cocycle {K G V : Type*} [Field K] [Group G]
    [AddCommGroup V] [Module K V] {p : ℕ} [Fact p.Prime] [CharP K p] (N : ℕ)
    (R : G →* Module.End K V) (w : G → K) {z : G → V}
    (hz : ∀ g h, z (g*h) = z g + w g • R g (z h))
    (hpower : ∀ g, w (g^(p^N)) = 1) (hne : ∃ t, z t ≠ 0) (g : G) : w g = 1 := by
  obtain ⟨t, ht⟩ := hne
  let χ : G →* K := {
    toFun := w
    map_one' := by simpa using hpower 1
    map_mul' := fun a b ↦ sub_eq_zero.1
      ((smul_eq_zero.1 (associator_annihilates R w hz a b t)).resolve_right ht) }
  have hr : (w g) ^ (p^N) = 1 := (map_pow χ g _).symm.trans (hpower g)
  have hz' : (w g - 1) ^ (p^N) = 0 := by rw [sub_pow_char_pow, hr, one_pow, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hz')

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {E O K σ n : Type}
  [Field E] [EmbeddedNumberField E] [CommRing O] [Field K] [CharP K p]
  [Fintype σ] [Fintype n] [DecidableEq n]

theorem field_point_le_untwisted (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod (p^N)))
    (x : σ → K) (e : O →+* K) (ρ : Gal(Ω/E) →* Matrix n n O)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n K)) :
    selmerModule (pointTwist lam x e ρ) S L K ≤ selmerModule (fun g ↦ (ρ g).map e) S L K := by
  intro c hc
  obtain ⟨hlocal, hS, hL, hconst⟩ := mem_selmerModule_iff.1 hc
  refine mem_selmerModule_iff.2 ⟨?_, hS, hL, hconst⟩
  by_cases hzero : c = 0
  · subst c
    simp
  have hne : ∃ t, c t ≠ 0 := by simpa [funext_iff] using hzero
  let w (g : Gal(Ω/E)) := eval x (universalChar lam g)
  let act := actionRep K (n → K) (e.mapMatrix.toMonoidHom.comp ρ)
  have coc (a b : Gal(Ω/E)) : c (a*b) = c a + w a • act a (c b) := by
    rw [hlocal]
    change c a + (w a • (ρ a).map e) • c b = c a + w a • ((ρ a).map e • c b)
    rw [smul_assoc]
  have hq (a : Gal(Ω/E)) : w (a ^ p ^ N) = 1 := by
    have hcast : (p : ZMod (p^N)) ^ N = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    simp [w, eval_universalChar, map_pow, toAdd_pow, nsmul_eq_mul, hcast]
  intro g h
  have hw := scalar_one_of_residual_cocycle N act w coc hq hne g
  simpa only [pointTwist, show eval x (universalChar lam g) = 1 from hw, one_smul] using hlocal g h

end New.Selmer.DatumAudit
