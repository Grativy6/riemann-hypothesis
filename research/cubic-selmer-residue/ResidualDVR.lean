import ResidualPoint
import Lib.GaloisRep.Main.DivisibleSelmerModules

noncomputable section

namespace New.Selmer.DatumAudit

open Matrix.Module MvPolynomial Submodule Module IsLocalRing IsDiscreteValuationRing

variable {p : ℕ} [Fact p.Prime] {N : ℕ} {E σ n O R : Type} [Field E] [EmbeddedNumberField E]
  [Fintype σ] [Fintype n] [DecidableEq n] [CommRing O] [CommRing R] [IsLocalRing R]

/-- A matrix acting on the residue field acts through its entrywise reduction. -/
theorem residue_action (M : Matrix n n R) (u : n → ResidueField R) :
    M.map (residue R) • u = M • u := by
  ext i
  simp [Matrix.Module.smul_apply, Algebra.smul_def]

omit [Fact p.Prime] [IsLocalRing R] in
theorem map_point_matrix {K : Type} [CommRing K] (f : R →+* K)
    (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod (p^N))) (x : σ → R) (e : O →+* R)
    (ρ : Gal(Ω/E) →* Matrix n n O) (g : Gal(Ω/E)) :
    (pointTwist lam x e ρ g).map f = pointTwist lam (f ∘ x) (f.comp e) ρ g := by
  ext i j
  simp [pointTwist, eval_universalChar, Function.comp_def]

/-- At the residue field of the target DVR, a nonzero point cocycle also obeys the untwisted
cocycle equation. Its locality and its linear relations are unchanged. -/
theorem residue_point_le [CharP (ResidueField R) p]
    (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod (p^N))) (x : σ → R) (e : O →+* R)
    (ρ : Gal(Ω/E) →* Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n R)) :
    selmerModule (pointTwist lam x e ρ) S L (ResidueField R) ≤
      selmerModule (fun g ↦ (ρ g).map e) S L (ResidueField R) := by
  intro c hc
  have fields := (mem_selmerModule_iff.1 hc)
  let f := residue R
  have hres : c ∈ selmerModule (pointTwist lam (f ∘ x) (f.comp e) ρ) S ∅ (ResidueField R) := by
    refine mem_selmerModule_iff.2 ⟨?_, fields.2.1, by simp [mem_obeying], fields.2.2.2⟩
    intro g h
    rw [← map_point_matrix, residue_action]
    exact fields.1 g h
  have plain := (mem_selmerModule_iff.1 (field_point_le_untwisted lam (f ∘ x) (f.comp e) ρ S ∅ hres)).1
  refine mem_selmerModule_iff.2 ⟨?_, fields.2⟩
  intro g h
  have eq : ((ρ g).map e).map f = (ρ g).map (f.comp e) := by ext; rfl
  rw [← residue_action ((ρ g).map e), eq]
  exact plain g h

/-- Vanishing at the untwisted residue field kills every point and every precision over this
DVR. The proof uses the actual torsion of its divisible quotient. -/
theorem all_precisions_zero {A : Type} [CommRing A] [DVR A] [CharP (ResidueField A) p]
    (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod (p^N))) (e : O →+* A)
    (ρ : Gal(Ω/E) →* Matrix n n O) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n A))
    (plain : selmerModule (fun g ↦ (ρ g).map e) S L (ResidueField A) = ⊥)
    (x : σ → A) {a : A} (ha : a ≠ 0) :
    length A (selmerModule (pointTwist lam x e ρ) S L (QuotSpan a)) = 0 ∧
    length A (selmerModule (pointTwist lam x e ρ) S L (DivisibleQuot A)) = 0 := by
  let act := pointTwist lam x e ρ
  have hz : selmerModule act S L (ResidueField A) = ⊥ :=
    eq_bot_iff.2 ((residue_point_le lam x e ρ S L).trans_eq plain)
  obtain ⟨π,hπ⟩ := exists_irreducible A
  have hsmall : length A (selmerModule act S L (QuotSpan π)) = 0 := by
    change length A (selmerModule act S L (A ⧸ Ideal.span {π})) = 0
    rw [← hπ.maximalIdeal_eq]
    change length A (selmerModule act S L (ResidueField A)) = 0
    exact (congrArg (fun U : Submodule A (Gal(Ω/E) → n → ResidueField A) ↦ length A U) hz).trans Module.length_bot
  have hbig : length A (selmerModule act S L (DivisibleQuot A)) ≤ 0 :=
    (length_selmerModule_divisibleQuot_le act S L hπ.ne_zero
      (by rw [hsmall,addVal_uniformizer hπ]; exact zero_lt_one)).trans_eq hsmall
  exact ⟨nonpos_iff_eq_zero.1 ((length_selmerModule_le_divisibleQuot act S L ha).trans hbig),
    nonpos_iff_eq_zero.1 hbig⟩

end New.Selmer.DatumAudit
