import ResidualDVR

noncomputable section

namespace New.Selmer.DatumAudit

open Finset Finsupp Module Matrix.Module Submodule
open scoped Classical

variable {E n A R K K' : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  [CommRing A] [CommRing R] [Field K] [Field K']

theorem mapRel_compose (e : A →+* R) (f : R →+* K) (row : Gal(Ω/E) →₀ Matrix n n A) :
    mapRel f (mapRel e row) = mapRel (f.comp e) row := by
  ext g i j
  rfl

/-- On values in a field with an algebra map, matrix and relation coefficients may be
reduced before testing the Selmer conditions. -/
theorem membership_over_field [Algebra R K] (ρ : Gal(Ω/E) → Matrix n n R)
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

private theorem read_mapped (e : A →+* K) (row : Gal(Ω/E) →₀ Matrix n n A) (z : Gal(Ω/E) → n → K) :
    relEval K (mapRel e row) z = row.sum fun g m ↦ m.map e • z g := by
  rw [relEval_apply, mapRel, sum_mapRange_index (by simp)]
  rfl

/-- Projecting a cocycle over an extension field by any linear form gives an honest
cocycle for the original matrices and original rows. -/
theorem project_cocycle [Algebra K K'] (e : A →+* K) (f : A →+* K')
    (he : ∀ a, f a = algebraMap K K' (e a)) (l : K' →ₗ[K] K)
    (ρ : Gal(Ω/E) → Matrix n n A) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n A))
    {z : Gal(Ω/E) → n → K'}
    (hz : z ∈ selmerModule (fun g ↦ (ρ g).map f) S (mapRel f '' L) K') :
    (fun g i ↦ l (z g i)) ∈ selmerModule (fun g ↦ (ρ g).map e) S (mapRel e '' L) K := by
  have mul_scalar (a : A) (b : K') : l (f a * b) = e a * l b := by
    rw [he]
    simpa [Algebra.smul_def] using l.map_smul (e a) b
  have vec (M : Matrix n n A) (v : n → K') (i : n) :
      l ((M.map f • v) i) = (M.map e • (l ∘ v)) i := by
    simp only [Matrix.Module.smul_apply,Matrix.map_apply,smul_eq_mul,map_sum,mul_scalar,Function.comp_apply]
  obtain ⟨hc, hu, hl, hcont⟩ := mem_selmerModule_iff.1 hz
  refine mem_selmerModule_iff.2 ⟨?_, ?_, ?_, hcont.comp (fun v i ↦ l (v i))⟩
  · intro g h
    ext i
    simp only [hc,Pi.add_apply,map_add,vec,Function.comp_def]
  · intro g hg
    funext i
    simp [hu g hg]
  · refine mem_obeying.2 ?_
    rintro _ ⟨row,hrow,rfl⟩
    have hzero := mem_obeying.1 hl (mapRel f row) ⟨row,hrow,rfl⟩
    funext i
    have transport : l (relEval K' (mapRel f row) z i) =
        relEval K (mapRel e row) (fun g j ↦ l (z g j)) i := by
      rw [read_mapped f, read_mapped e, sum, sum, Finset.sum_apply, Finset.sum_apply, map_sum]
      exact sum_congr rfl fun g _ ↦ vec (row g) (z g) i
    rw [← transport,hzero,Pi.zero_apply,map_zero]
    rfl

/-- It suffices to rule out cocycles once in the coefficient residue field. -/
theorem field_change_zero [Algebra K K'] (e : A →+* K) (f : A →+* K')
    (he : ∀ a, f a = algebraMap K K' (e a))
    (ρ : Gal(Ω/E) → Matrix n n A) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n A))
    (hzero : selmerModule (fun g ↦ (ρ g).map e) S (mapRel e '' L) K = ⊥) :
    selmerModule (fun g ↦ (ρ g).map f) S (mapRel f '' L) K' = ⊥ := by
  apply eq_bot_iff.2
  intro z hz
  change z = 0
  funext g i
  apply (forall_dual_apply_eq_zero_iff K _).1
  intro l
  have h := project_cocycle e f he l ρ S L hz
  rw [hzero,Submodule.mem_bot] at h
  exact congrFun (congrFun h g) i

/-- Mapping every coefficient into a larger residue field preserves a cocycle and reflects
whether it is zero. This direction needs only the injective map of fields. -/
theorem extend_cocycle (i : K →+* K') (e : A →+* K) (f : A →+* K')
    (he : ∀ a, f a = i (e a)) (ρ : Gal(Ω/E) → Matrix n n A) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n A)) {z : Gal(Ω/E) → n → K}
    (hz : z ∈ selmerModule (fun g ↦ (ρ g).map e) S (mapRel e '' L) K) :
    (fun g j ↦ i (z g j)) ∈ selmerModule (fun g ↦ (ρ g).map f) S (mapRel f '' L) K' := by
  have vec (M : Matrix n n A) (v : n → K) (j : n) :
      i ((M.map e • v) j) = (M.map f • (i ∘ v)) j := by
    simp [Matrix.Module.smul_apply,he]
  obtain ⟨hc,hu,hl,hconst⟩ := mem_selmerModule_iff.1 hz
  refine mem_selmerModule_iff.2 ⟨?_,?_,?_,hconst.comp (fun v j ↦ i (v j))⟩
  · intro g h
    ext j
    simp only [hc,Pi.add_apply,map_add,vec,Function.comp_def]
  · intro g hg
    funext j
    simp [hu g hg]
  · refine mem_obeying.2 ?_
    rintro _ ⟨row,hrow,rfl⟩
    have hh := mem_obeying.1 hl (mapRel e row) ⟨row,hrow,rfl⟩
    funext j
    have transport : i (relEval K (mapRel e row) z j) =
        relEval K' (mapRel f row) (fun g j ↦ i (z g j)) j := by
      rw [read_mapped e, read_mapped f, sum, sum, Finset.sum_apply, Finset.sum_apply, map_sum]
      exact sum_congr rfl fun g _ ↦ vec (row g) (z g) j
    rw [← transport,hh,Pi.zero_apply,map_zero]
    rfl

theorem field_change_reflect_zero (i : K →+* K') (e : A →+* K) (f : A →+* K')
    (he : ∀ a, f a = i (e a)) (ρ : Gal(Ω/E) → Matrix n n A) (S : Set (FinPlace E))
    (L : Set (Gal(Ω/E) →₀ Matrix n n A))
    (zero : selmerModule (fun g ↦ (ρ g).map f) S (mapRel f '' L) K' = ⊥) :
    selmerModule (fun g ↦ (ρ g).map e) S (mapRel e '' L) K = ⊥ := by
  apply eq_bot_iff.2
  intro z hz
  have h := extend_cocycle i e f he ρ S L hz
  rw [zero,Submodule.mem_bot] at h
  change z = 0
  funext g j
  apply i.injective
  simpa using congrFun (congrFun h g) j

end New.Selmer.DatumAudit
