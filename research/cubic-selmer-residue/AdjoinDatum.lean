import FixedDatumLength

noncomputable section

namespace New.Selmer.DatumAudit

open Finset MvPolynomial
open scoped Classical NNReal ENNReal NNRat

variable {p : ℕ} [ThePrime p] {O : CoeffRing p} {E ι κ J : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] {n : ι → Type} [∀ i,Fintype (n i)] [∀ i,DecidableEq (n i)]
  {d : J → Type} [∀ i,Fintype (d i)] [∀ i,DecidableEq (d i)] {S₀ : Finset (FinPlace E)}
  {g₀ : Gal(Ω/E)} {T₀ : ∀ i, SelmerDatum p S₀ g₀ O.val (n i)} {Y : κ → StickelbergerSystem p S₀ g₀}
  {s₀ N : ℕ} {r : ℚ≥0}
  (X : TwistPolynomials T₀ Y s₀ r N) (T : ∀ i, SelmerDatum p S₀ g₀ O.val (d i))

/-- Carry the identical prime set, characters, systems, and system points into a frame with
any family of residually vanishing Selmer data. Their datum polynomials are the constant one. -/
def withData (hz : ∀ i, residueZero (T i) X.auxPrimes) : TwistPolynomials T Y s₀ r N where
  auxPrimes := X.auxPrimes
  auxiliary := X.auxiliary
  two_mul_card_le := X.two_mul_card_le
  primeChar := X.primeChar
  isFromU1_primeChar := X.isFromU1_primeChar
  exists_eq_ofAdd_one := X.exists_eq_ofAdd_one
  systemPoly := X.systemPoly
  systemPoint := X.systemPoint
  le_ellVal_systemPoint := X.le_ellVal_systemPoint
  ellVal_systemPoly_le := X.ellVal_systemPoly_le
  groupRingEval_eq_eval := X.groupRingEval_eq_eval
  datumPoly _ := 1
  datumPoint _ _ := 0
  le_ellVal_datumPoint _ _ := by simp [ellVal_zero]
  ellVal_datumPoly_le _ := by simp [ellVal]
  length_le z h i _ := by
    simpa [ellVal] using twisted_zero_of_residue (T i) X.auxPrimes X.primeChar z h (hz i)

/-- On the same frame and the same powered character, adding such a family imposes
no extra failing cases. The conclusion is an equivalence at every finite error. -/
theorem same_smallTwist [IsEmpty ι] (hz : ∀ i, residueZero (T i) X.auxPrimes)
    (z : X.auxPrimes → intQpBar p) (h : ∀ v, (z v : PadicAlgCl p) ^ p ^ N = 1) (ε : ℝ≥0) (j : ℕ) :
    IsSmallTwist T Y ε X.auxPrimes (X.twist h ^ j) ↔ IsSmallTwist T₀ Y ε X.auxPrimes (X.twist h ^ j) := by
  rw [X.twist_pow h j]
  constructor
  · intro good
    exact { isFromU1 := good.isFromU1, length_le := fun i ↦ isEmptyElim i,
            ellVal_value_le := good.ellVal_value_le, sum_le_of_isTameGenerator := good.sum_le_of_isTameGenerator }
  · intro good
    exact { isFromU1 := good.isFromU1,
            length_le := fun i ↦ (twisted_zero_of_residue (T i) X.auxPrimes X.primeChar (z^j)
              (X.coe_pow_apply_pow_eq_one h j) (hz i)).mono zero_le,
            ellVal_value_le := good.ellVal_value_le, sum_le_of_isTameGenerator := good.sum_le_of_isTameGenerator }

/-- Trying to attach the constant one as a universal bound when the residual module is
nonzero fails already at the ordinary zero point of positive precision. -/
theorem one_impossible {Q : Finset (FinPlace E)} {n' : Type} [Fintype n'] [DecidableEq n']
    {T' : SelmerDatum p S₀ g₀ O.val n'}
    {σ : Type} [Fintype σ] (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod (p^N)))
    (hbad : ¬ residueZero T' Q) (M : ℕ) (hM : 0 < M) :
    ¬ BoundsSelmer p M lam T'.ρ (unionWithConj T'.places Q) T'.classRelations 1 :=
  fun h ↦ hbad ((bounds_one_iff lam T'.ρ _ _ M hM).1 h)

end New.Selmer.DatumAudit
