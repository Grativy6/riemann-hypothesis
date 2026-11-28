import CanonicalField
import PairInputs

noncomputable section

namespace New.Selmer.DatumAudit.Cubic.Source

open Finset Filter IsLocalRing
open New.Selmer.SupportAudit.Seventeen
open scoped Classical

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {O : CoeffRing 17} (H : Source E O)

private theorem fresh (S : Finset (FinPlace E)) (hin : H.places ⊆ S) (n : ℕ) :
    ∃ P : FinPlace E, P ∉ S ∧ star P ∉ S ∧ P.q.Prime ∧
      ∃ d : AuxPrimeData E (17^(n+1)), IsAuxPrimeDataAt (placesDividing E 17) P d ∧
        H.residual d.frob ≠ 1 := by
  have hm : H.place ∈ H.marked := by simp [marked]
  have hz : H.g₀ ∈ inertiaAbove ((↑S : Set (FinPlace E)) \
      (Set.conjClosure (↑(∅ : Finset (FinPlace E))) ∪ placesDividing E 17)) := by
    obtain ⟨v,rfl,A,hA,hi⟩ := H.inertia
    exact ⟨H.place, ⟨hin (mem_union_left _ hm), by simpa using (H.marked_off _ hm).1⟩, A,hA,hi⟩
  have near : {g | H.residual g ≠ 1} ∈ nhds H.g₀ := by
    filter_upwards [(H.fromU1.isLocallyConstant.comp (residue O.val)).eventually_eq H.g₀] with g h
    exact (show H.residual g = H.residual H.g₀ from h) ▸ H.residual_detects
  obtain ⟨P,off,hq,d,detect,-,data⟩ := exists_isAuxPrimeDataAt (ℓ := 17) (n+1) ∅
    S.finite_toSet (Subgroup.subset_normalClosure hz) near
  obtain ⟨hP,hcP⟩ : P ∉ S ∧ star P ∉ S := not_or.1 off
  exact ⟨P,hP,hcP,hq,d,data _ (by simp),detect⟩

private theorem from_reading {v : FinPlace E} (off : v ∉ H.places) (soff : star v ∉ H.places)
    {B : ClosurePlace} (hB : IsPlaceOver B v) {φ : Gal(Ω/E)} (hf : IsFrob B v.q φ)
    (read : H.residual φ ≠ 1) (qone : (v.q : ResidueField O.val) = 1) :
    v ∉ placesDividing E 17 ∧ ∀ A : ClosurePlace, IsPlaceOver A v →
      (∀ s ∈ inertiaGroup Gal(Ω/E) A, H.residual s = 1) ∧
        ∃ σ : Gal(Ω/E), IsFrob A v.q σ ∧ H.residual σ ≠ (v.q : ResidueField O.val) := by
  have hm : H.place ∈ H.places := mem_union_left _ (by simp [marked])
  refine ⟨fun h ↦ off (mem_union_right _ (by simpa using h)), ?_⟩
  intro A hA
  constructor
  · intro s hs
    have hn : v ≠ H.place := fun eq ↦ off (eq ▸ hm)
    have hsn : star v ≠ H.place := fun eq ↦ soff (eq ▸ hm)
    have he := H.fromU1.eq_one_of_mem_inertiaAbove s
      ⟨v, by simp [Set.conjClosure,hn,hsn], A,hA,hs⟩
    change residue O.val (H.character s) = 1
    rw [he,map_one]
  · obtain ⟨t,ht⟩ := hB.exists_smul Gal(Ω/E) hA
    refine ⟨t*φ*t⁻¹, ht ▸ hf.conj t, ?_⟩
    rwa [qone,map_mul,map_mul,mul_right_comm,← map_mul,mul_inv_cancel,map_one,one_mul]

private theorem conjugate_readings {n : ℕ} {v : FinPlace E} {d : AuxPrimeData E (17^(n+1))}
    (hd : IsAuxPrimeDataAt (placesDividing E 17) v d) (off : v ∉ H.places) (soff : star v ∉ H.places)
    (detect : H.residual d.frob ≠ 1) : separated (p := 17) H.residual ({v,star v} : Set (FinPlace E)) := by
  let : CharP (ResidueField O.val) 17 := coeff_residue_characteristic O
  have hm : v.q ≡ 1 [MOD 17] := hd.norm_modEq.of_dvd (by simp [pow_succ])
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add v.one_lt_q.le).1 hm.symm
  have qone : (v.q : ResidueField O.val) = 1 := by
    rw [hk,Nat.cast_add,Nat.cast_mul,(CharP.cast_eq_zero_iff _ 17 17).2 dvd_rfl,zero_mul,add_zero,Nat.cast_one]
  intro w hw
  rcases hw with rfl | hw
  · exact H.from_reading off soff hd.isPlaceOver hd.isFrob detect qone
  · obtain rfl : w = star v := hw
    have detect' : H.residual (conjGal d.frob) ≠ 1 := by
      intro h
      have hi := H.fromU1.apply_idOrConjInv false d.frob
      have hr : H.residual ((conjGal d.frob)⁻¹) = H.residual d.frob := congrArg (residue O.val) hi
      apply detect
      rw [← hr]
      calc
        H.residual ((conjGal d.frob)⁻¹) = H.residual ((conjGal d.frob)⁻¹) * H.residual (conjGal d.frob) := by rw [h,mul_one]
        _ = H.residual (((conjGal d.frob)⁻¹) * conjGal d.frob) := (map_mul _ _ _).symm
        _ = 1 := by rw [inv_mul_cancel,map_one]
    exact H.from_reading soff (by simpa using off) hd.isPlaceOver.conjPlace_star
      (by simpa using hd.isFrob.conjPlace_conjGal) detect' (by simpa using qone)

/-- The auxiliary-prime supplier can meet the residual mismatch at both pairs, at every
positive level, while avoiding any prescribed finite set of places. -/
theorem exists_separated_pair (height : ℕ) (avoid : Finset (FinPlace E)) :
    ∃ B : PairData H.places height, B.first ∉ avoid ∧ B.second ∉ avoid ∧
      separated (p := 17) H.residual (↑(B.places ∪ B.places.image star) : Set (FinPlace E)) := by
  let S := H.places ∪ avoid
  obtain ⟨u,hu,hus,huq,l,hl,dl⟩ := H.fresh S subset_union_left height
  obtain ⟨v,hv,hvs,hvq,r,hr,dr⟩ := H.fresh (insert u S)
    (fun x hx ↦ mem_insert_of_mem (mem_union_left avoid hx)) height
  simp only [mem_insert,not_or] at hv hvs
  have ne : u ≠ v := Ne.symm hv.1
  have sn : star u ≠ v := fun he ↦ hvs.1 (by rw [← he,star_star])
  have noH (x : FinPlace E) (hx : x ∉ S) : x ∉ H.places := fun h ↦ hx (mem_union_left _ h)
  let B : PairData H.places height := {
    first := u, second := v, distinct := ne, leftData := l, rightData := r, leftAt := hl, rightAt := hr
    auxiliary := by
      intro w hw
      rcases mem_insert.1 hw with h | h
      · subst w; exact ⟨noH _ hu,huq,by simp [hl.star_ne,sn],noH _ hus⟩
      · obtain rfl : w = v := mem_singleton.1 h
        exact ⟨noH _ hv.2,hvq,by simp [hvs.1,hr.star_ne],noH _ hvs.2⟩ }
  refine ⟨B,fun ha ↦ hu (mem_union_right _ ha),fun ha ↦ hv.2 (mem_union_right _ ha),?_⟩
  have gu := H.conjugate_readings hl (noH _ hu) (noH _ hus) dl
  have gv := H.conjugate_readings hr (noH _ hv.2) (noH _ hvs.2) dr
  intro w hw
  have : w = u ∨ w = v ∨ w = star u ∨ w = star v := by
    simpa [B,PairData.places,or_assoc,or_left_comm,or_comm] using hw
  rcases this with h | h | h | h
  · exact gu w (Or.inl h)
  · exact gv w (Or.inl h)
  · exact gu w (Or.inr h)
  · exact gv w (Or.inr h)

end New.Selmer.DatumAudit.Cubic.Source
