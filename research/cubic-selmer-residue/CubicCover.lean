import CubicDatum
import AdjoinDatum
import SupportFilter
import UnramifiedCover

noncomputable section

namespace New.Selmer.DatumAudit.Cubic.Source

open Finset Filter Submodule IsLocalRing Matrix.Module NumberField
open scoped Classical

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {O : CoeffRing 17} (H : Source E O)

abbrev residual : Gal(Ω/E) →* ResidueField O.val :=
  (residue O.val).toMonoidHom.comp H.character

lemma residual_detects : H.residual H.g₀ ≠ 1 := by
  have hu := (residue_ne_zero_iff_isUnit _).2 (cubic_differences (H.cube _) H.detects).1
  simpa [map_sub, sub_ne_zero, residual] using hu

lemma witness_at (v : FinPlace E) (hv : v ∈ H.marked) {A : ClosurePlace} (hA : IsPlaceOver A v) :
    ∃ t : inertiaGroup Gal(Ω/E) A, H.character t = H.character H.g₀ := by
  obtain ⟨g, ⟨v', rfl, B, hB, hi⟩, val⟩ := H.witness v hv
  obtain ⟨s,hs⟩ := hB.exists_smul Gal(Ω/E) hA
  refine ⟨⟨s*g*s⁻¹, hs ▸ hi.conj s⟩,?_⟩
  rw [map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul, val]

/-- Kernel-inertia elements at every canonical place have zero value. The separation
hypothesis concerns only the newly admitted primes. -/
theorem canonical_kernel_inertia (hcyc : ∃ g : Gal(Ω/E), (cyclotomicCharIn O.val Ω 17 (conjGal g) : O.val) = 2)
    {Q : Finset (FinPlace E)} [CharP (ResidueField O.val) 17]
    (gap : separated (p := 17) H.residual (↑(Q ∪ Q.image star) : Set (FinPlace E)))
    {c : Gal(Ω/E) → Unit → ResidueField O.val}
    (hc : c ∈ selmerModule (H.datum hcyc).ρ (unionWithConj (H.datum hcyc).places Q)
      (H.datum hcyc).classRelations (ResidueField O.val)) :
    (∀ g h, c (g*h) = c g + lineRep H.residual g • c h) ∧ IsLocallyConstant c ∧ c H.g₀ = 0 ∧
    ∀ (v : FinPlace E) (t : inertiaGroup Gal(Ω/E) (placeOver v)),
      H.residual t = 1 → c t = 0 := by
  let T := H.datum hcyc
  obtain ⟨coc, unr, obey, lc⟩ := mem_selmerModule_iff.1 hc
  have action (g : Gal(Ω/E)) (z : Unit → ResidueField O.val) :
      T.ρ g • z = lineRep H.residual g • z := by
    change lineRep H.character g • z = _
    rw [← residue_action (lineRep H.character g)]
    congr 1
  have coc' (a b : Gal(Ω/E)) : c (a*b) = c a + lineRep H.residual a • c b := by
    rw [coc];exact congrArg (c a + ·) (action a _)
  have norm : c H.g₀ = 0 := by
    have hmem : Finsupp.single T.γ (1 : Matrix Unit Unit O.val) ∈ T.classRelations := Or.inr rfl
    have val := mem_obeying.1 obey (Finsupp.single T.γ 1) hmem
    simpa [T,datum] using val
  refine ⟨coc',lc,norm,?_⟩
  intro v t ht
  have hA := FinPlace.isPlaceOver_placeOver v
  by_cases hQ : v ∈ Q ∪ Q.image star
  · obtain ⟨hp, certify⟩ := gap v hQ
    obtain ⟨hθ,φ,hφ,mis⟩ := certify (placeOver v) hA
    exact no_inertia_of_mismatch coc' lc hA (hA.valuation_natCast_eq_one_iff.2 hp) hθ hφ mis t
  by_cases hv : v ∈ H.marked
  · obtain ⟨g,he⟩ := H.witness_at v hv hA
    obtain ⟨h17,h3⟩ := H.marked_off v hv
    have away : (placeOver v).valuation ((3*17 : ℕ) : Ω) = 1 := by
      simp only [Nat.cast_mul, map_mul, hA.valuation_natCast_eq_one_iff.2 h3,
        hA.valuation_natCast_eq_one_iff.2 h17, one_mul]
    have hcube (k : Gal(Ω/E)) : H.residual k ^ 3 = 1 := by
      change ((residue O.val) (H.character k))^3 = 1
      rw [← map_pow, H.cube, map_one]
    have detect : H.residual g ≠ 1 := by
      change (residue O.val) (H.character g) ≠ 1
      rw [he]
      exact H.residual_detects
    exact no_kernel_inertia H.residual hA away hcube (H.fromU1.isLocallyConstant.comp _) coc' lc g t detect ht
  by_cases h17 : v ∈ placesDividing E 17
  · have local_rows : c ∈ obeying T.localRelations (ResidueField O.val) :=
      mem_obeying.2 fun row hr ↦ mem_obeying.1 obey row (Or.inl hr)
    have vals := T.mem_obeying_localRelations_iff.1 local_rows ⟨v,h17⟩
    let d : decompGroup Gal(Ω/E) (placeOver v) := ⟨t,t.property.left⟩
    have test : Finsupp.single d (1 : Matrix Unit Unit O.val) ∈
        relationsOn (T.Z ⟨v,h17⟩) := by
      intro z hz
      change z ∈ (⊥ : Submodule O.val _) at hz
      rw [Submodule.mem_bot] at hz
      subst z
      simp
    simpa [d] using mem_obeying.1 vals (Finsupp.single d 1) test
  · apply unr _
    refine ⟨v,?_,placeOver v,hA,t.property⟩
    simpa [unionWithConj,T,datum,places,marked,Set.conjClosure,and_assoc] using
      (show v ∉ H.places ∧ v ∉ Q ∧ star v ∉ Q from ⟨by simpa [places,hv] using h17, fun h ↦ hQ (mem_union_left _ h),
        fun h ↦ hQ (mem_union_right _ (mem_image.2 ⟨star v,h,star_star v⟩))⟩)

/-- The Galois input from a character field. Conjugate inertia is expressed in the fixed
absolute closure so the statement does not depend on the chosen places. -/
theorem zero_from_character_field (hcyc : ∃ g : Gal(Ω/E), (cyclotomicCharIn O.val Ω 17 (conjGal g) : O.val) = 2)
    {Q : Finset (FinPlace E)} [CharP (ResidueField O.val) 17]
    (gap : separated (p := 17) H.residual (↑(Q ∪ Q.image star) : Set (FinPlace E)))
    {F : Type} [Field F] [EmbeddedNumberField F] [IsTotallyComplex F]
    {Γ : Type} [Group Γ] [TopologicalSpace Γ] [MulSemiringAction Γ Ω] [IsProGalois Γ F Ω]
    (r : Γ →* Gal(Ω/E)) (cont : Continuous r) (cover : r.range = H.residual.ker)
    (compatible : ∀ (v : FinPlace F) (g : Γ), g ∈ inertiaGroup Γ (placeOver v) →
      ∃ (w : FinPlace E) (s : Gal(Ω/E)) (t : inertiaGroup Gal(Ω/E) (placeOver w)),
        r g = s * t * s⁻¹)
    (class_bound : ¬ 17 ∣ classNumber F) : residueZero (H.datum hcyc) Q := by
  apply eq_bot_iff.2
  intro c hc
  obtain ⟨coc,lc,normal,lo⟩ := H.canonical_kernel_inertia hcyc gap hc
  let z (g : Gal(Ω/E)) := c g ()
  have co (g h : Gal(Ω/E)) : z (g*h) = z g + H.residual g * z h := by
    simpa [z,lineRep_scalar,smul_assoc] using congrFun (coc g h) ()
  have one : z 1 = 0 := by simpa using co 1 1
  have hu (v : FinPlace F) (g : Γ) (hi : g ∈ inertiaGroup Γ (placeOver v)) : z (r g) = 0 := by
    have inker : H.residual (r g) = 1 := by
      change r g ∈ H.residual.ker
      rw [← cover]
      exact ⟨g,rfl⟩
    obtain ⟨w,s,t,eq⟩ := compatible v g hi
    have conjval : H.residual (s*t*s⁻¹) = H.residual t := by
      rw [map_mul,map_mul,mul_right_comm,← map_mul,mul_inv_cancel,map_one,one_mul]
    have ht : H.residual t = 1 := conjval.symm.trans (eq ▸ inker)
    have zero : z t = 0 := congrFun (lo w t ht) ()
    rw [eq,co,co,zero,mul_zero,add_zero,map_mul,ht,mul_one,← co,mul_inv_cancel,one]
  have hz := normalized_zero_from_cover H.residual r cover cont class_bound z co
    (lc.comp (fun v ↦ v ())) H.residual_detects (congrFun normal ()) hu
  change c = 0
  funext g i
  cases i
  exact congrFun hz g

end New.Selmer.DatumAudit.Cubic.Source
