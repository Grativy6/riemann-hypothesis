import New.Congruences.Selmer.OneSystem

noncomputable section
open New Finsupp Matrix.Module
namespace Hearthline.PushPull

variable {O Λ Γ Δ n B : Type*} [CommRing O] [CommRing Λ] [Fintype n] [DecidableEq n]
  [AddCommGroup B] [Module O B]

/-- Summing coefficients along an arbitrary map and pulling the observations back give
exactly the same reading. Only the support of the relation is summed. -/
theorem evaluate_push (π : Γ → Δ) (f : Γ →₀ Matrix n n O) (w : Δ → n → B) :
    relEval B (f.mapDomain π) w = relEval B f (w ∘ π) :=
  Finsupp.linearCombination_mapDomain (Matrix n n O) π f

theorem push_change (π : Γ → Δ) (ev : Λ →+* O) (f : Γ →₀ Matrix n n Λ) :
    (mapRel ev f).mapDomain π = mapRel ev (f.mapDomain π) :=
  Finsupp.mapDomain_mapRange π f _ _ (map_add ev.mapMatrix)

/-- Pulling back one function tests all the local families, even when different indices
go to the same entry. -/
theorem all_restrictions {ι : Type*} {U : ι → Type*}
    (π : (i : ι) → U i → Δ) (L : (i : ι) → Set (U i →₀ Matrix n n O)) (w : Δ → n → B) :
    w ∈ obeying (⋃ i, Finsupp.mapDomain (π i) '' L i) B ↔
      ∀ i, (w ∘ π i) ∈ obeying (L i) B := by
  simp only [mem_obeying, Set.forall_mem_iUnion, Set.forall_mem_image, evaluate_push]

theorem coordinate [Fintype Δ] (π : Γ → Δ) (ev : Λ →+* O) (w : Δ × n → B)
    (f : Γ →₀ Matrix n n Λ) (i : n) :
    ∑ c : Δ × n, ev (f.mapDomain π c.1 i c.2) • w c =
      relEval B (mapRel ev f) (fun g j ↦ w (π g,j)) i := by
  have move := congrFun (evaluate_push π (mapRel ev f) (Function.curry w)) i
  rw [push_change] at move
  refine Eq.trans ?_ move
  rw [relEval_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_apply, Fintype.sum_prod_type]
  simp only [Matrix.Module.smul_apply, mapRel, Finsupp.mapRange_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, Function.curry_apply]

end Hearthline.PushPull
