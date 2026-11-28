import ResidueLayer

noncomputable section

namespace New.Selmer.LengthAudit

open Finset Finsupp Module Matrix.Module Submodule
open scoped Classical

section Ring
variable {E n R K : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  [CommRing R] [CommRing K]

/-- Matrix and row coefficients can be mapped before testing membership on values in an
algebra. The target may be a finite quotient with nilpotent elements. -/
theorem membership_mapped [Algebra R K] (ρ : Gal(Ω/E) → Matrix n n R)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n R)) (z : Gal(Ω/E) → n → K) :
    z ∈ selmerModule ρ S L K ↔ z ∈ selmerModule (fun g ↦ (ρ g).map (algebraMap R K))
      S (mapRel (algebraMap R K) '' L) K := by
  have act (A : Matrix n n R) (v : n → K) : (A.map (algebraMap R K)) • v = A • v := by
    ext i
    simp [Matrix.Module.smul_apply,Algebra.smul_def]
  have read (row : Gal(Ω/E) →₀ Matrix n n R) :
      relEval K (mapRel (algebraMap R K) row) z = relEval K row z := by
    rw [relEval_apply,relEval_apply,mapRel,sum_mapRange_index (by simp)]
    exact Finset.sum_congr rfl fun g _ ↦ act (row g) (z g)
  have rows : z ∈ obeying (mapRel (algebraMap R K) '' L) K ↔ z ∈ obeying L K := by
    simp only [mem_obeying, Set.forall_mem_image, read]
  simp only [mem_selmerModule_iff, act, rows]

end Ring

section Extension
variable {E n k B I : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  [Field k] [CommRing B] [Algebra k B] [FiniteDimensional k B] [Fintype I]
  (ρ : Gal(Ω/E) → Matrix n n k) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n k))

/-- Extending a residue-field basis gives a basis of the genuine solution module over any
finite-dimensional coefficient algebra, including a nonreduced one. A linear projection
onto each field coordinate preserves every row and the local conditions. -/
def coefficientEquiv (b : Basis I k (selmerModule ρ S L k)) :
    (I → B) ≃ₗ[B] selmerModule (fun g ↦ (ρ g).map (algebraMap k B)) S
      (mapRel (algebraMap k B) '' L) B := by
  let V := selmerModule (fun g ↦ (ρ g).map (algebraMap k B)) S (mapRel (algebraMap k B) '' L) B
  let K := selmerModule ρ S L k
  let column (j : I) : V := ⟨fun g i ↦ algebraMap k B ((b j).val g i),
    (membership_mapped ρ S L _).1 (map_coefficients (Algebra.linearMap k B) (b j).property)⟩
  let expand : (I → B) →ₗ[B] V := Fintype.linearCombination B column
  have project (l : B →ₗ[k] k) (v : I → B) (g : Gal(Ω/E)) (i : n) :
      l ((expand v).val g i) = (b.equivFun.symm (fun j ↦ l (v j))).val g i := by
    rw [b.equivFun_symm_apply]
    change l (((∑ j, v j • column j : V).val) g i) = _
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,map_sum]
    apply sum_congr rfl
    intro j _
    change l (v j * algebraMap k B ((b j).val g i)) = l (v j) * (b j).val g i
    rw [mul_comm (v j),← Algebra.smul_def,map_smul,mul_comm]
    rfl
  apply LinearEquiv.ofBijective expand
  constructor
  · apply LinearMap.ker_eq_bot.1
    apply LinearMap.ker_eq_bot'.2
    intro v hv
    funext j
    apply (forall_dual_apply_eq_zero_iff k _).1
    intro l
    have hz : b.equivFun.symm (fun i ↦ l (v i)) = 0 := by
      apply Subtype.ext
      funext g i
      rw [← project l v g i,hv]
      simp
    have image : (fun i ↦ l (v i)) = (0 : I → k) := calc
      _ = b.equivFun (b.equivFun.symm (fun i ↦ l (v i))) := (b.equivFun.apply_symm_apply _).symm
      _ = b.equivFun 0 := congrArg _ hz
      _ = 0 := b.equivFun.map_zero
    exact congrFun image j
  · intro z
    let e := Module.finBasis k B
    let proj (j : Fin (finrank k B)) : B →ₗ[k] k := (LinearMap.proj j).comp e.equivFun.toLinearMap
    let part (j : Fin (finrank k B)) : K := ⟨fun g i ↦ proj j (z.val g i),
      map_coefficients (proj j) ((membership_mapped ρ S L _).2 z.property)⟩
    let v (i : I) := e.equivFun.symm (fun j ↦ b.equivFun (part j) i)
    have component (j : Fin (finrank k B)) : (fun i ↦ proj j (v i)) = b.equivFun (part j) := by
      funext i
      exact congrFun (e.equivFun.apply_symm_apply _) j
    refine ⟨v,Subtype.ext ?_⟩
    funext g i
    apply e.equivFun.injective
    funext j
    change proj j ((expand v).val g i) = proj j (z.val g i)
    rw [project,component,b.equivFun.symm_apply_apply]

end Extension

section FiniteLength
variable {A E n k I : Type} [CommRing A] [DVR A] [Field E] [EmbeddedNumberField E]
  [Fintype n] [DecidableEq n] [Field k] [Fintype I] {a : A}
  [Algebra k (QuotSpan a)] [FiniteDimensional k (QuotSpan a)]

/-- When the reduced action and the reduced defining rows descend to the field k, each
independent residual cocycle gives one full copy of A/(a). -/
theorem length_at_descended_basis (S : Set (FinPlace E)) (ρ : Gal(Ω/E) → Matrix n n A)
    (L : Set (Gal(Ω/E) →₀ Matrix n n A)) (σ : Gal(Ω/E) → Matrix n n k)
    (R : Set (Gal(Ω/E) →₀ Matrix n n k)) (b : Basis I k (selmerModule σ S R k))
    (act : ∀ g, (ρ g).map (algebraMap A (QuotSpan a)) = (σ g).map (algebraMap k (QuotSpan a)))
    (rows : mapRel (algebraMap A (QuotSpan a)) '' L = mapRel (algebraMap k (QuotSpan a)) '' R) :
    length A (selmerModule ρ S L (QuotSpan a)) = Fintype.card I * IsDiscreteValuationRing.addVal A a := by
  let V := selmerModule (fun g ↦ (σ g).map (algebraMap k (QuotSpan a))) S
    (mapRel (algebraMap k (QuotSpan a)) '' R) (QuotSpan a)
  have same : selmerModule ρ S L (QuotSpan a) = V.restrictScalars A := by
    ext z
    rw [membership_mapped]
    simp only [act,rows]
    rfl
  rw [same]
  have eq := ((coefficientEquiv (B := QuotSpan a) σ S R b).restrictScalars A).length_eq
  change length A V = _
  rw [← eq,Module.length_pi_of_fintype]
  simp [Finset.sum_const,length_quot_span_eq_addVal,nsmul_eq_mul]

end FiniteLength

end New.Selmer.LengthAudit
