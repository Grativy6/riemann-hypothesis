import FiniteBoard

noncomputable section
open New IsLocalRing Polynomial
open Hearthline.SharpAtPoints Hearthline.FiniteBoard
open scoped Classical

namespace Hearthline.ResidueArity

variable {R : Type} [CommRing R] [DVR R] {a x : R}

/-- One intermediate point and one deep point above every residue rule out a common
sharp polynomial. This does not require the residue field to be finite. -/
theorem full_residue_obstruction (ha : a ≠ 0) (han : ¬IsUnit a)
    (hx : ¬IsUnit x) (hxa : ¬a ∣ x) (rep : ResidueField R → R)
    (section_eq : ∀ u, residue R (rep u) = u) :
    ¬∃ P : R[X], sharpOn a (insert x (Set.range fun u ↦ a*rep u)) P := by
  rintro ⟨P,hP⟩
  rcases (exists_sharp_iff ha han _).1 ⟨P,hP⟩ with easy | ⟨c,hc⟩
  · exact (easy x (Set.mem_insert _ _)).elim hx hxa
  · have inSet : a*rep (residue R c) ∈ insert x (Set.range fun u ↦ a*rep u) :=
      Set.mem_insert_of_mem _ ⟨_,rfl⟩
    have n := (residue_ne_zero_iff_isUnit _).2 (hc _ inSet)
    exact n (by rw [map_sub,section_eq,sub_self])

/-- With q residues and an intermediate point, q+1 is the smallest possible size of
an obstructing board. Every board with at most q points still has a shared witness. -/
theorem smallest_finite_obstruction [Fintype (ResidueField R)] (ha : a ≠ 0) (han : ¬IsUnit a)
    (hx : ¬IsUnit x) (hxa : ¬a ∣ x) :
    (∀ T : Finset R, T.card ≤ Fintype.card (ResidueField R) → ∃ P : R[X], sharpOn a (T : Set R) P) ∧
    ∃ S : Finset R, S.card = Fintype.card (ResidueField R)+1 ∧ ¬∃ P : R[X], sharpOn a (S : Set R) P := by
  refine ⟨shared_up_to_residue_size ha han,?_⟩
  choose rep rep_eq using (residue_surjective (R := R))
  let deep := Finset.univ.image fun u ↦ a*rep u
  have inj : Function.Injective (fun u ↦ a*rep u) := fun i j eq ↦
    (rep_eq i).symm.trans ((congrArg (residue R) (mul_left_cancel₀ ha eq)).trans (rep_eq j))
  have out : x ∉ deep := by
    intro mem
    obtain ⟨u,_,eq⟩ := Finset.mem_image.1 mem
    exact hxa ⟨rep u,eq.symm⟩
  refine ⟨insert x deep,by simp [out,deep,Finset.card_image_of_injective _ inj],?_⟩
  simpa [deep] using full_residue_obstruction ha han hx hxa rep rep_eq

/-- Over an infinite residue field, any finite set of observations leaves a residue
free for a translated linear polynomial. -/
theorem any_finite_when_residue_infinite [Infinite (ResidueField R)] (ha : a ≠ 0) (S : Finset R) :
    ∃ P : R[X], sharpOn a (S : Set R) P := by
  have bounded := S.finite_toSet.preimage (Set.injOn_of_injective (mul_right_injective₀ ha))
  obtain ⟨u,hu⟩ := (bounded.image (residue R)).exists_notMem
  obtain ⟨c,hc⟩ := residue_surjective (R := R) u
  refine ⟨_,shifted_linear c (fun y hy ↦ (residue_ne_zero_iff_isUnit _).1 ?_)⟩
  intro h
  have eq := (sub_eq_zero.1 (by simpa using h : residue R y - residue R c = 0)).trans hc
  exact hu ⟨y,hy,eq⟩

end Hearthline.ResidueArity
