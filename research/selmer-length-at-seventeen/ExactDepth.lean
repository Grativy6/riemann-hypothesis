import CoefficientBasis

noncomputable section

namespace New.Selmer.LengthAudit

open Module Submodule IsDiscreteValuationRing IsLocalRing

variable {A E k I : Type} [CommRing A] [DVR A] [Field E] [EmbeddedNumberField E]
  [Field k] [Fintype I]

/-- If every cocycle at depth d+1 has zero first reading and the coefficients at depth d
descend to the residual system, each residual basis vector contributes exactly d units
of length to the full divisible-coefficient module. -/
theorem length_eq_rank_mul_depth {π : A} (hπ : Irreducible π) (d : ℕ)
    [Algebra k (QuotSpan (π^d))] [FiniteDimensional k (QuotSpan (π^d))]
    (ρ : Gal(Ω/E) → Matrix Unit Unit A) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix Unit Unit A))
    (σ : Gal(Ω/E) → Matrix Unit Unit k) (R : Set (Gal(Ω/E) →₀ Matrix Unit Unit k))
    (b : Basis I k (selmerModule σ S R k))
    (next : ∀ c ∈ selmerModule ρ S L (QuotSpan (π^(d+1))), ∀ g i, firstReading hπ d (c g i) = 0)
    (act : ∀ g, (ρ g).map (algebraMap A (QuotSpan (π^d))) = (σ g).map (algebraMap k (QuotSpan (π^d))))
    (rows : mapRel (algebraMap A (QuotSpan (π^d))) '' L = mapRel (algebraMap k (QuotSpan (π^d))) '' R) :
    length A (selmerModule ρ S L (DivisibleQuot A)) = (Fintype.card I : ℕ∞)*d := by
  have dead (c) (hc : c ∈ selmerModule ρ S L (QuotSpan (π^(d+1)))) : π^d • c = 0 :=
    funext₂ fun g i ↦ (kill_iff_first_zero hπ d _).2 (next c hc g i)
  rw [length_eq_of_next_quotient ρ S L hπ d dead,
    length_at_descended_basis S ρ L σ R b act rows,addVal_pow,addVal_uniformizer hπ,nsmul_one]

end New.Selmer.LengthAudit
