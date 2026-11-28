import New.Congruences.Selmer.OneSystem
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic

noncomputable section
open Submodule Module New New.Selmer MvPolynomial

namespace Hearthline.FiniteRows

variable {Λ O r k B : Type} [CommRing Λ] [CommRing O] [Fintype k] [DecidableEq k]
  [AddCommGroup B] [Module O B]

/-- For fixed w after specialization, the original rows that annihilate w form a
submodule over the source ring. This does not need a flat specialization. -/
def vanishingRows (e : Λ →+* O) (w : k → B) : Submodule Λ (k → Λ) where
  carrier := {v | ∑ j, e (v j) • w j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro u v hu hv
    change ∑ j, e ((u+v) j) • w j = 0
    simpa [add_smul, Finset.sum_add_distrib] using congrArg₂ (· + ·) hu hv
  smul_mem' := by
    intro c v hv
    change ∑ j, e (c * v j) • w j = 0
    change ∑ j, e (v j) • w j = 0 at hv
    simp only [map_mul, mul_smul, ← Finset.smul_sum, hv, smul_zero]

omit [DecidableEq k] in
/-- Finite generation of the row span alone suffices. Select original rows over Λ once.
They give literally equal kernels after every ring map and for every coefficient module. -/
theorem select_original (A : Matrix r k Λ) (finite_span : (span Λ (Set.range A.row)).FG) :
    ∃ s : Finset r, ∀ (S : Type) [CommRing S] (e : Λ →+* S) (M : Type)
      [AddCommGroup M] [Module S M],
      matrixKernel (A.map e) M =
        matrixKernel ((A.submatrix (fun i : s ↦ i.val) id).map e) M := by
  classical
  obtain ⟨v, hv, same⟩ :=
    (fg_span_iff_fg_span_finset_subset (R := Λ) (Set.range A.row)).1 finite_span
  choose index hit using fun z : v ↦ hv z.property
  let s : Finset r := Finset.univ.image index
  refine ⟨s, fun S _ e M _ _ ↦ ?_⟩
  ext w
  rw [mem_matrixKernel, mem_matrixKernel]
  constructor
  · intro h i
    exact h i.val
  · intro h i
    let K := vanishingRows e w
    have contains : span Λ (Set.range A.row) ≤ K := by
      rw [same, Submodule.span_le]
      intro z hz
      let a : v := ⟨z,hz⟩
      have inside : index a ∈ s := Finset.mem_image_of_mem index (Finset.mem_univ a)
      rw [← show A.row (index a) = z from hit a]
      exact h ⟨_,inside⟩
    exact contains (subset_span (Set.mem_range_self i))

omit [DecidableEq k] in
theorem finite_rows [IsNoetherianRing Λ] (A : Matrix r k Λ) :
    ∃ s : Finset r, ∀ (S : Type) [CommRing S] (e : Λ →+* S) (M : Type)
      [AddCommGroup M] [Module S M],
      matrixKernel (A.map e) M =
        matrixKernel ((A.submatrix (fun i : s ↦ i.val) id).map e) M :=
  select_original A (IsNoetherian.noetherian _)

variable {E n σ : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n] [Fintype σ]
  {q ℓ M : ℕ} [NeZero ℓ] {S : Set (FinPlace E)} {h : σ → Gal(Ω/E) →* Multiplicative (ZMod q)}
  {ρ : Gal(Ω/E) →* Matrix n n O}

/-- In particular, the matrix supplied by OneSystem for any Noetherian coefficient ring
admits a finite row and column presentation before choosing a target or a point. -/
theorem finite_selmer_matrix [IsNoetherianRing O]
    (hh : ∀ j, IsLocallyConstant (h j)) (hr : IsLocallyConstant (reduceModPow ℓ M ρ))
    (hs : S.Finite) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ (i j : Type) (_ : Fintype i) (_ : Fintype j) (A : Matrix i j (MvPolynomial σ O)),
      ∀ (O' : Type) [CommRing O'] (e : O →+* O') (x : σ → O'),
        Nonempty (selmerAtPoint ℓ M h ρ S L e x ≃ₗ[O']
          matrixKernel (A.map (eval₂Hom e x)) (QuotSpan (ℓ^M : O'))) := by
  classical
  obtain ⟨i,j,_,A,hA⟩ := exists_matrix_selmerAtPoint_equiv hh hr hs L
  obtain ⟨t,ht⟩ := finite_rows A
  refine ⟨t,j,inferInstance,inferInstance,A.submatrix (fun i : t ↦ i.val) id,fun O' _ e x ↦ ?_⟩
  obtain ⟨f⟩ := hA O' e x
  exact ⟨f.trans (LinearEquiv.ofEq _ _ (ht O' (eval₂Hom e x) _))⟩

/-- A finite set of maximal minors now suffices for every DVR-valued point at once. -/
theorem finite_valuation_readings [IsNoetherianRing O]
    (hh : ∀ j, IsLocallyConstant (h j)) (hr : IsLocallyConstant (reduceModPow ℓ M ρ))
    (hs : S.Finite) (L : Set (Gal(Ω/E) →₀ Matrix n n O)) :
    ∃ F : Finset (MvPolynomial σ O), ∀ (O' : Type) [CommRing O'] [DVR O'] [CharZero O']
      (e : O →+* O') (x : σ → O'),
      IsLeast ((fun P ↦ IsDiscreteValuationRing.addVal O' (eval₂ e x P)) '' (F : Set _))
        (length O' (selmerAtPoint ℓ M h ρ S L e x)) := by
  classical
  obtain ⟨i,j,_,_,A,hA⟩ := finite_selmer_matrix hh hr hs L
  have fin : (maximalMinors A (ℓ^M)).Finite := Set.finite_range _
  refine ⟨fin.toFinset,fun O' _ _ _ e x ↦ ?_⟩
  obtain ⟨f⟩ := hA O' e x
  rw [Set.Finite.coe_toFinset, f.length_eq, ← show eval₂Hom e x (ℓ^M : MvPolynomial σ O) = ℓ^M by simp]
  exact isLeast_length_matrixKernel A (ℓ^M) (eval₂Hom e x) (by simp [NeZero.ne])

end Hearthline.FiniteRows
