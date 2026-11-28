import RankOneLocal

noncomputable section

namespace New.Selmer.DatumAudit

open Finset Filter IsDiscreteValuationRing Module Matrix.Module
open scoped Classical NNReal ENNReal

namespace Cubic

scoped instance prime17 : ThePrime 17 where out := by decide

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

/-- The finite-character input to the rank-one construction. Its local, global and Selmer
lengths are deliberately absent from the fields. -/
structure Source (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (O : CoeffRing 17) where
  place : FinPlace E
  character : Gal(Ω/E) →* O.val
  fromU1 : IsFromU1 (placesDividing E 17) {place} character
  cube (g : Gal(Ω/E)) : character g ^ 3 = 1
  away_three : place ∉ (placesDividing E 3).conjClosure
  g₀ : Gal(Ω/E)
  inertia : g₀ ∈ inertiaAbove {place}
  detects : character g₀ ≠ 1

variable {O : CoeffRing 17} (H : Source E O)

theorem cubic_differences {x : O.val} (hx : x^3 = 1) (hne : x ≠ 1) :
    IsUnit (x-1) ∧ IsUnit (x^2-1) := by
  have poly : (x - 1) * (x^2+x+1) = 0 := by linear_combination hx
  have sum := (mul_eq_zero.1 poly).resolve_left (sub_ne_zero.2 hne)
  have prod : (x-1) * (x^2-1) = 3 := by linear_combination hx - sum
  have unit_nat (n : ℕ) (hn : ¬ 17 ∣ n) : IsUnit (n : O.val) := by
    simpa only [map_natCast] using (PadicInt.isUnit_natCast_iff.2 hn).map (algebraMap ℤ_[17] O.val)
  have unit : IsUnit (3 : O.val) := by simpa only [Nat.cast_ofNat] using unit_nat 3 (by decide)
  rw [← prod] at unit
  exact ⟨isUnit_of_mul_isUnit_left unit, isUnit_of_mul_isUnit_right unit⟩

namespace Source

def marked : Finset (FinPlace E) := {H.place,star H.place}
def places : Finset (FinPlace E) := H.marked ∪ (placesDividing E 17).toFinite.toFinset

lemma witness (w : FinPlace E) (hw : w ∈ H.marked) :
    ∃ g ∈ inertiaAbove {w}, H.character g = H.character H.g₀ := by
  obtain he | he := mem_insert.1 hw
  · subst w
    exact ⟨_, H.inertia, rfl⟩
  · have hs : w = star H.place := mem_singleton.1 he
    subst w
    obtain ⟨v, rfl, A, hA, hg⟩ := H.inertia
    exact ⟨idOrConjInv false H.g₀, ⟨_, rfl, conjPlace A, hA.conjPlace_star, inv_mem hg.conjPlace_conjGal⟩,
      H.fromU1.apply_idOrConjInv false _⟩

lemma marked_off (w : FinPlace E) (hw : w ∈ H.marked) :
    w ∉ placesDividing E 17 ∧ w ∉ placesDividing E 3 := by
  constructor
  · intro h
    obtain ⟨g, ⟨v, rfl, A, hA, hg⟩, hval⟩ := H.witness w hw
    exact H.detects (hval.symm.trans (H.fromU1.eq_one_of_mem_decompGroup h hA hg.1))
  · have hp := H.away_three
    rcases mem_insert.1 hw with h | h
    · subst w
      exact fun hv ↦ hp (Or.inl hv)
    · obtain rfl := mem_singleton.1 h
      exact fun hv ↦ hp (Or.inr hv)

lemma local_zero (w : FinPlace E) (hw : w ∈ H.marked) : localTerm (lineRep H.character) w = 0 := by
  obtain ⟨g, ⟨v, rfl, B, hB, hg⟩, hval⟩ := H.witness w hw
  obtain ⟨s, hs⟩ := hB.exists_smul Gal(Ω/E) (FinPlace.isPlaceOver_placeOver v)
  have hin : s*g*s⁻¹ ∈ inertiaGroup Gal(Ω/E) (placeOver v) := hs ▸ hg.conj s
  have he : H.character (s*g*s⁻¹) = H.character H.g₀ := by
    rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, hval]
  have off := H.marked_off v hw
  exact localTerm_zero H.character H.fromU1.isLocallyConstant H.cube v off.1 off.2
    ⟨s*g*s⁻¹,hin⟩ (he ▸ (cubic_differences (H.cube _) H.detects).1)

lemma placeTerms_zero : placeTerms 17 (lineRep H.character) H.places = 0 := by
  refine sum_eq_zero fun w hw ↦ H.local_zero w ?_
  obtain ⟨hwS, hnot⟩ := mem_filter.1 hw
  exact (mem_union.1 hwS).resolve_right (by simpa using hnot)

lemma firstTerms_zero : firstPrimeTerms 17 (lineRep H.character) H.g₀ = 0 := by
  refine sum_eq_zero fun b _ ↦ ?_
  rw [det_line_minus_one, H.fromU1.apply_idOrConjInv]
  exact addVal_eq_zero_iff.2 (cubic_differences (H.cube _) H.detects).1

/-- A concrete rank-one datum with zero local and global excess, once a Frobenius of
cyclotomic value two has been exhibited in the ambient field. -/
def datum (hcyc : ∃ g : Gal(Ω/E), (cyclotomicCharIn O.val Ω 17 (conjGal g) : O.val) = 2) :
    SelmerDatum 17 H.places H.g₀ O.val Unit where
  nonempty := inferInstance
  ρ := lineRep H.character
  isLocallyConstant M := H.fromU1.isLocallyConstant.comp (fun u : O.val ↦
    ((algebraMap O.val (Matrix Unit Unit O.val)) u).map (Ideal.Quotient.mk (.span {(17 : O.val)^M})))
  places := H.places
  subset := le_rfl
  placesDividing_subset := by simp [places]
  unramified g hg := by
    have h : H.character g = 1 := H.fromU1.eq_one_of_mem_inertiaAbove _ (by
      obtain ⟨w, hw, A, hA, hi⟩ := hg
      have hm : w ∉ H.marked := fun hin ↦ hw (mem_union_left _ hin)
      have off : w ≠ H.place ∧ w ≠ star H.place := by simpa [marked] using hm
      have off' : star w ≠ H.place := fun he ↦ off.2 (by simpa using congrArg star he)
      exact ⟨w, by simp [Set.conjClosure, off.1, off'], A, hA, hi⟩)
    simp [lineRep_scalar,h]
  Z _ := ⊥
  finite_Z _ := inferInstance
  coboundary_mem_Z w b := by
    apply (Submodule.mem_bot O.val).2
    ext g i
    have hg := H.fromU1.eq_one_of_mem_decompGroup w.property (FinPlace.isPlaceOver_placeOver w.val) g.property
    simp [lineRep_scalar, hg]
  span_range_eq_top := span_lineRep _
  sum_finrank_Z_le := by simp
  congruenceTerm_ne_top := by
    obtain ⟨g,hg⟩ := hcyc
    rw [globalTerm_zero H.character (fun s ↦ H.fromU1.apply_idOrConjInv false s) hg]
    simp
  localTerms_ne_top := by rw [H.placeTerms_zero,H.firstTerms_zero]; simp
  γ := H.g₀
  ζ := H.character H.g₀
  γ_mem_inertiaAbove := by
    obtain ⟨v, rfl, A, hA, hg⟩ := H.inertia
    have hv : H.place ∈ H.marked := by simp [marked]
    exact ⟨H.place, ⟨mem_union_left _ hv, (H.marked_off H.place hv).1⟩, A, hA, hg⟩
  ρ_eq_smul_one b := by rw [lineRep_scalar, H.fromU1.apply_idOrConjInv]
  isUnit_sq_sub_one := (cubic_differences (H.cube _) H.detects).2

lemma beta_zero (hcyc : ∃ g : Gal(Ω/E), (cyclotomicCharIn O.val Ω 17 (conjGal g) : O.val) = 2) :
    (H.datum hcyc).β = 0 := by
  obtain ⟨g,hg⟩ := hcyc
  change congruenceTerm 17 (lineRep H.character) +
    (placeTerms 17 (lineRep H.character) H.places + firstPrimeTerms 17 (lineRep H.character) H.g₀) = 0
  rw [globalTerm_zero H.character (fun s ↦ H.fromU1.apply_idOrConjInv false s) hg,
    H.placeTerms_zero, H.firstTerms_zero, add_zero, add_zero]

end Source
end Cubic
end New.Selmer.DatumAudit
