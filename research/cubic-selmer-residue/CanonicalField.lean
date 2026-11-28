import CubicCover

noncomputable section

namespace New.Selmer.DatumAudit.Cubic.Source

open NumberField MulAction Subgroup IsLocalRing
open scoped Classical Pointwise

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {O : CoeffRing 17} (H : Source E O)

instance open_residual_kernel : Fact (IsOpen (H.residual.ker : Set Gal(Ω/E))) :=
  ⟨(H.fromU1.isLocallyConstant.comp (residue O.val)) {1}⟩

/-- The fixed field is determined by the actual residual character. -/
abbrev characterField : IntermediateField E Ω := fixedFieldOf H.residual.ker

instance finite_characterField : NumberField H.characterField where
  to_finiteDimensional := FiniteDimensional.trans ℚ E H.characterField

instance complex_characterField : IsTotallyComplex H.characterField :=
  isTotallyComplex_of_algebra E _

/-- A place of the character field restricts to a place of the base. After conjugation its
inertia lies in the canonical base inertia group. -/
theorem kernel_inertia_over_base (v : FinPlace H.characterField) (g : H.residual.ker)
    (hg : g ∈ inertiaGroup H.residual.ker (placeOver v)) :
    ∃ (w : FinPlace E) (s : Gal(Ω/E)) (t : inertiaGroup Gal(Ω/E) (placeOver w)),
      (g : Gal(Ω/E)) = s * t * s⁻¹ := by
  have hA := FinPlace.isPlaceOver_placeOver v
  obtain ⟨w,hw⟩ := exists_isPlaceOver_of_val_ne_one E (x := (v.q : Ω))
    (Nat.cast_ne_zero.2 v.q_pos.ne') hA.valuation_q_lt_one.ne
  obtain ⟨s,hs⟩ := (FinPlace.isPlaceOver_placeOver w).exists_smul Gal(Ω/E) hw
  have big : (g : Gal(Ω/E)) ∈ inertiaGroup Gal(Ω/E) (placeOver v) := hg
  have ht := big.conj s⁻¹
  have plac : s⁻¹ • placeOver v = placeOver w := calc
    _ = s⁻¹ • (s • placeOver w) := congrArg (fun B : ClosurePlace ↦ s⁻¹ • B) hs.symm
    _ = _ := inv_smul_smul s (placeOver w)
  rw [plac, inv_inv] at ht
  refine ⟨w,s,⟨s⁻¹ * (g : Gal(Ω/E)) * s,mem_inertiaGroup_iff.2 ht⟩,?_⟩
  dsimp
  group

/-- The only global arithmetic test is the class number of this canonical field.
The local test is the Frobenius mismatch at the added auxiliary primes. -/
theorem residue_zero_of_class_number
    (hcyc : ∃ g : Gal(Ω/E), (cyclotomicCharIn O.val Ω 17 (conjGal g) : O.val) = 2)
    {Q : Finset (FinPlace E)} (gap : separated (p := 17) H.residual (↑(Q ∪ Q.image star) : Set (FinPlace E)))
    (hclass : ¬ 17 ∣ classNumber H.characterField) : residueZero (H.datum hcyc) Q := by
  let : CharP (IsLocalRing.ResidueField O.val) 17 := coeff_residue_characteristic O
  exact H.zero_from_character_field (F := H.characterField) hcyc gap H.residual.ker.subtype
    continuous_subtypeVal (by simp) (H.kernel_inertia_over_base) hclass

end New.Selmer.DatumAudit.Cubic.Source
