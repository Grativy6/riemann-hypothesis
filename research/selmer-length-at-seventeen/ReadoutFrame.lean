import RootTable
import New.Congruences.Selmer.GeneralTheorem

noncomputable section

namespace New.Selmer.LengthAudit

open Finset MvPolynomial
open scoped NNReal ENNReal NNRat Classical

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private local instance : ThePrime 17 := ⟨⟩

/-- Integer-coefficient polynomial in the two designated variables. -/
def datumPolynomial {σ : Type} (v w : σ) : MvPolynomial σ (intQpBar 17) := readout (X v) (X w)

theorem eval_datumPolynomial {σ : Type} (v w : σ) (x : σ → intQpBar 17) :
    eval x (datumPolynomial v w) = readout (x v) (x w) := by
  simp only [datumPolynomial,readout,FrobeniusRows.quadratic,map_add,map_mul,map_pow,map_ofNat,eval_X]

variable {E κ n : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  [Fintype n] [DecidableEq n] {O : CoeffRing 17}
  {S : Finset (FinPlace E)} {g : Gal(Ω/E)} {T₀ : Empty → SelmerDatum 17 S g O.val n}
  {Y : κ → StickelbergerSystem 17 S g}

/-- Package the three arithmetic length bounds at the fixed prime set into a nonempty
project datum slot. The retained system polynomials and exponent characters are the ones
already on this frame. The length table is the input identified in the paper. -/
def withQuadratic (X : TwistPolynomials T₀ Y 4 (1/16) 2) (T : SelmerDatum 17 S g O.val n)
    (v w : X.auxPrimes) (distinct : v ≠ w) (a : intQpBar 17) (ha : IsPrimitiveRoot a (17^1))
    (table : ∀ (z : X.auxPrimes → intQpBar 17) (h : ∀ p, (z p : PadicAlgCl 17)^17^2=1),
      T.TwistedLengthLe X.auxPrimes (X.twist h) (rootLength (z v) (z w))) :
    TwistPolynomials (fun _ : Unit ↦ T) Y 4 (1/16) 2 := by
  have a17 : a^17=1 := by simpa using ha.pow_eq_one
  have depth : ellVal (a-1).val = ((1/16 : ℝ≥0) : ℝ≥0∞) := by
    rw [ellVal_sub_one_of_isPrimitiveRoot (h := 0) ha,show Nat.totient (17^(0+1)) = 16 by decide]
    norm_num
  let base (j : X.auxPrimes) : intQpBar 17 := if j=v then a-1 else 0
  refine {
    auxPrimes := X.auxPrimes, auxiliary := X.auxiliary, two_mul_card_le := X.two_mul_card_le
    primeChar := X.primeChar, isFromU1_primeChar := X.isFromU1_primeChar
    exists_eq_ofAdd_one := X.exists_eq_ofAdd_one
    systemPoly := X.systemPoly, systemPoint := X.systemPoint
    le_ellVal_systemPoint := X.le_ellVal_systemPoint, ellVal_systemPoly_le := X.ellVal_systemPoly_le
    groupRingEval_eq_eval := X.groupRingEval_eq_eval
    datumPoly := fun _ ↦ datumPolynomial v w, datumPoint := fun _ ↦ base
    le_ellVal_datumPoint := ?_, ellVal_datumPoly_le := ?_, length_le := ?_ }
  · intro _ j
    by_cases h : j=v
    · simpa [base,h] using depth.ge
    · simp [base,h,ellVal_zero]
  · intro _
    rw [eval_datumPolynomial]
    have va := readout_all_roots a 1 (show a^289=1 by rw [show 289=17*17 by decide,pow_mul,a17,one_pow]) (by simp)
    have val : ellVal (readout (base v) (base w)).val = 1/8 := by
      simpa [base,Ne.symm distinct,rootLength,ha.ne_one (by decide),a17] using va
    rw [val]
    refine le_trans ?_ (le_add_of_nonneg_left zero_le)
    apply (ENNReal.toReal_le_toReal (by norm_num) (by finiteness)).1
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_div]
  · intro z h _ _
    have value := readout_all_roots (z v) (z w) (Subtype.ext (h v)) (Subtype.ext (h w))
    rw [eval_datumPolynomial,value]
    exact table z h

end New.Selmer.LengthAudit
