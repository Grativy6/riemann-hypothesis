import New.Congruences.Selmer.MainSummands
import New.Congruences.Selmer.GeneralTheorem
import Lib.General.NumberTheory.ImaginaryQuadraticField

noncomputable section

namespace New.Selmer.DatumAudit

open Filter Finset Submodule Module IsDiscreteValuationRing Matrix.Module
open scoped Classical NNReal ENNReal

def lineRep {G O : Type} [Group G] [CommRing O] (θ : G →* O) : G →* Matrix Unit Unit O :=
  (algebraMap O (Matrix Unit Unit O)).toMonoidHom.comp θ

theorem lineRep_scalar {G O : Type} [Group G] [CommRing O] (θ : G →* O) (g : G) :
    lineRep θ g = θ g • 1 := by
  change algebraMap O (Matrix Unit Unit O) (θ g) = _
  exact Algebra.algebraMap_eq_smul_one _

theorem span_lineRep {G O : Type} [Group G] [CommRing O] (θ : G →* O) :
    span O (Set.range (lineRep θ)) = ⊤ := by
  apply eq_top_iff.2
  intro m _
  have he : m = m () () • (1 : Matrix Unit Unit O) := by
    ext i j
    cases i
    cases j
    simp
  have hone : (1 : Matrix Unit Unit O) ∈ span O (Set.range (lineRep θ)) :=
    subset_span ⟨1, map_one _⟩
  rw [he]
  exact Submodule.smul_mem _ _ hone

theorem det_line_minus_one {G O : Type} [Group G] [CommRing O] (θ : G →* O) (g : G) :
    (lineRep θ g - 1).det = θ g - 1 := by simp [Matrix.det_unique, lineRep_scalar]

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {O : Type} [CommRing O] [PadicIntegerRing O ℓ]

omit [NumberField.IsCMField E] in
/-- Nontrivial scalar inertia with unit difference makes the local excess zero, at a place
away from both the finite character exponent and the coefficient prime. -/
theorem localTerm_zero {C : CoeffRing ℓ} (θ : Gal(Ω/E) →* C.val) (hc : IsLocallyConstant θ) {m : ℕ}
    (hm : ∀ g, θ g ^ m = 1) (v : FinPlace E) (hvℓ : v ∉ placesDividing E ℓ)
    (hvm : v ∉ placesDividing E m) (γ : inertiaGroup Gal(Ω/E) (placeOver v))
    (hunit : IsUnit (θ γ - 1)) : localTerm (lineRep θ) v = 0 := by
  apply le_antisymm _ zero_le
  refine iSup₂_le fun a ha ↦ tsub_le_iff_left.2 ?_
  obtain ⟨M, hM⟩ := exists_dvd_ell_pow ℓ ha
  have hplace := FinPlace.isPlaceOver_placeOver v
  have huℓ := hplace.valuation_natCast_eq_one_iff.2 hvℓ
  have hum := hplace.valuation_natCast_eq_one_iff.2 hvm
  have hu : (placeOver v).valuation (m * ℓ ^ M : ℕ) = 1 := by simp [huℓ,hum]
  have near : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) (placeOver v) → lineRep θ g = 1 := by
    filter_upwards [hc.eventually_eq 1] with g he _
    simp [lineRep_scalar, he]
  have hpower (g : Gal(Ω/E)) (_ : g ∈ inertiaGroup Gal(Ω/E) (placeOver v)) :
      lineRep θ (g ^ m) = 1 := by simp [lineRep_scalar, hm]
  grw [length_localCocycles_le (nsmul_quot_eq_zero hM) hplace hpower near γ hu, length_ker_le_addVal_det]
  simp [lineRep_scalar, addVal_eq_zero_iff.2 hunit]

/-- A Frobenius of cyclotomic value two forces the conjugate-dual term of an anticyclotomic
line to vanish. The remaining scalar is the negative of a character value, which is a unit. -/
theorem globalTerm_zero (θ : Gal(Ω/E) →* O) (hanti : ∀ g, θ ((conjGal g)⁻¹) = θ g)
    {g : Gal(Ω/E)} (hcyc : (cyclotomicCharIn O Ω ℓ (conjGal g) : O) = 2) :
    congruenceTerm ℓ (lineRep θ) = 0 := by
  have h := congruenceTerm_le (ℓ := ℓ) (span_lineRep θ) (g := g) (lineRep_scalar θ g)
    (lineRep_scalar θ (conjGal g)⁻¹)
  rw [hanti, hcyc, show θ g - 2 * θ g = -θ g by ring] at h
  have hu : IsUnit (-θ g) := ((Group.isUnit g).map θ).neg
  simpa [addVal_eq_zero_iff.2 hu] using h

end New.Selmer.DatumAudit
