import CanonicalField
import PairInputs
import ExactLocalCost
import LevelWindow

noncomputable section

namespace New.Selmer.DatumAudit.Cubic

open Finset MvPolynomial
open New.Selmer.SupportAudit New.Selmer.SupportAudit.Seventeen
open scoped Classical ENNReal NNReal NNRat

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {O : CoeffRing 17} {height : ℕ}

/-- A rank-one source, two auxiliary places on its actual support, and the single group-ring
test. The starting support contains the coefficient-prime places required by the datum. -/
structure Frame (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (O : CoeffRing 17) (height : ℕ) where
  source : Source E O
  cycTwo : ∃ g : Gal(Ω/E), (cyclotomicCharIn O.val Ω 17 (conjGal g) : O.val) = 2
  primes : PairData source.places height
  a : intQpBar 17
  order_a : IsPrimitiveRoot a (17^1)
  idele : (𝔸f E)ˣ
  artin : artinMap Gal(Ω/E) idele = primes.leftData.tameGenerator

namespace Frame

variable (D : Frame E O height)

abbrev S₀ := D.source.places
abbrev T (_ : Unit) := D.source.datum D.cycTwo
abbrev T₀ (i : Empty) : SelmerDatum 17 D.S₀ D.source.g₀ O.val Unit := i.elim

def charUnits : Gal(Ω/E) →* (PadicAlgCl 17)ˣ :=
  ((algebraMap O.val (PadicAlgCl 17)).toMonoidHom.comp D.source.character).toHomUnits

lemma continuous_charUnits : Continuous D.charUnits :=
  (IsLocallyConstant.desc D.charUnits Units.val
    (D.source.fromU1.isLocallyConstant.comp (algebraMap O.val (PadicAlgCl 17))) Units.val_injective).continuous

lemma charUnits_detects : D.charUnits D.source.g₀ ≠ 1 :=
  fun eq ↦ D.source.detects (Subtype.ext (congrArg Units.val eq))

def Y (_ : Unit) : StickelbergerSystem 17 D.S₀ D.source.g₀ :=
  testSystem D.charUnits D.continuous_charUnits D.charUnits_detects D.S₀ D.primes.leftData.tameGenerator
    D.idele D.artin D.a (D.order_a.ne_one (by decide))

lemma beta : (D.Y ()).β = ellVal (1 - (D.a : PadicAlgCl 17)) :=
  beta_testSystem _ _ _ _ _ _ _ _ _

lemma baseline : (D.Y ()).β = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
  rw [D.beta, ← depth17 D.order_a]
  apply ellVal_congr_norm
  exact norm_sub_rev _ _

abbrev polynomials : TwistPolynomials D.T₀ D.Y 4 (1 / 16) (height + 1) where
  auxPrimes := D.primes.places
  auxiliary := D.primes.auxiliary
  two_mul_card_le := by simp [PairData.places, D.primes.distinct]
  primeChar := D.primes.chars
  isFromU1_primeChar v := (D.primes.data_at v).toIsFromU1
  exists_eq_ofAdd_one v :=
    ⟨_, ⟨v.val, rfl, (D.primes.data v).place, (D.primes.data_at v).isPlaceOver,
      (D.primes.data_at v).tame_gen.1⟩, (D.primes.data_at v).tame_gen.2.1⟩
  datumPoly i := i.elim
  datumPoint i := i.elim
  le_ellVal_datumPoint i := i.elim
  ellVal_datumPoly_le i := i.elim
  length_le _ _ i := i.elim
  systemPoly _ := 1 + X D.primes.left - C D.a
  systemPoint _ _ := 0
  le_ellVal_systemPoint _ _ := by simp [ellVal_zero]
  ellVal_systemPoly_le k := by
    cases k
    rw [D.beta]
    simp
  groupRingEval_eq_eval z hz k := by
    change groupRingEval _ (testElement _ D.idele D.a) = _
    rw [read_testElement (D.primes.fromU1 z hz) D.artin, D.primes.value_at_left z hz]
    simp


/-- The extra family is a genuine rank-one datum. Its polynomial is the constant one
when the arithmetic residue test succeeds. -/
def nonemptyPolynomials (res : residueZero (D.T ()) D.primes.places) :
    TwistPolynomials D.T D.Y 4 (1/16) (height+1) :=
  withData D.polynomials D.T (fun _ ↦ res)

section General

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {ι κ : Type} {n : ι → Type}
  [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)] {O : CoeffRing ℓ}
  {T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)} {Y : κ → StickelbergerSystem ℓ S₀ g₀}

/-- With empty Selmer index, the local total and the actual system values are together
necessary and sufficient at every finite error, including zero. -/
theorem small_iff_total_and_system [IsEmpty ι] {s₀ N : ℕ} {r : ℚ≥0}
    (X : TwistPolynomials T Y s₀ r N) {z : X.auxPrimes → intQpBar ℓ}
    (hs : placesDividing E ℓ ⊆ S₀) (hz : ∀ v, (z v : PadicAlgCl ℓ) ^ ℓ ^ N = 1) (ε : ℝ≥0) :
    IsSmallTwist T Y ε X.auxPrimes (X.twist hz) ↔
      2 * ∑ v : X.auxPrimes, ellVal (z v - 1).val ≤ ε ∧
      ∀ k, ellVal (groupRingEval (X.twist hz) ((Y k).element X.auxPrimes)) ≤ (Y k).β + ε := by
  let A (w : FinPlace E) := placeOver w
  have hA (w : FinPlace E) : IsPlaceOver (A w) w := FinPlace.isPlaceOver_placeOver w
  have hsum := X.sum_ellVal_twist_tameGenerator_sub_one_eq hs hz hA
    (fun w ↦ (hA w).isTameGenerator_tameGenerator)
  constructor
  · intro h
    exact ⟨hsum.symm.trans_le (h.sum_ellVal_tameGenerator_sub_one_le A hA), h.ellVal_value_le⟩
  · rintro ⟨budget, systems⟩
    exact {
      isFromU1 := X.isFromU1_twist hz
      length_le := fun i ↦ isEmptyElim i
      ellVal_value_le := systems
      sum_le_of_isTameGenerator := fun _ hplace _ hgen ↦
        (X.sum_ellVal_twist_tameGenerator_sub_one_eq hs hz hplace hgen).trans_le budget }

end General

lemma pair_sum (f : D.primes.places → ℝ≥0∞) :
    ∑ v, f v = f D.primes.left + f D.primes.right := by
  have hne : D.primes.left ≠ D.primes.right := fun h ↦ D.primes.distinct (congrArg Subtype.val h)
  have all : (univ : Finset D.primes.places) = {D.primes.left, D.primes.right} := by
    ext v
    constructor
    · intro _
      obtain h | h := mem_insert.1 v.property
      · have h' : v = D.primes.left := Subtype.ext h
        simp [h']
      · have h' : v = D.primes.right := Subtype.ext (mem_singleton.1 h)
        simp [h']
    · intro _
      exact mem_univ _
  rw [all, sum_insert (by simpa using hne), sum_singleton]

lemma measured_empty (z : D.primes.places → intQpBar 17)
    (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height + 1) = 1) (ε : ℝ≥0) :
    IsSmallTwist D.T₀ D.Y ε D.primes.places (D.polynomials.twist (ζ := z) hz) ↔
      2 * (ellVal (z D.primes.left - 1).val + ellVal (z D.primes.right - 1).val) ≤ ε ∧
      ellVal ((z D.primes.left : PadicAlgCl 17) - (D.a : PadicAlgCl 17)) ≤ ((1 / 16 : ℝ≥0) : ℝ≥0∞) + ε := by
  refine (small_iff_total_and_system D.polynomials (by simp [S₀,Source.places]) hz ε).trans ?_
  change (2 * ∑ v : D.primes.places, ellVal (z v - 1).val ≤ ε ∧
    ∀ k, ellVal (groupRingEval (pointChar D.primes.chars _ hz) ((D.Y k).element D.primes.places)) ≤
      (D.Y k).β + ε) ↔ _
  rw [D.pair_sum]
  apply and_congr_right
  intro _
  have he := read_testElement (D.primes.fromU1 z hz) D.artin D.a
  rw [D.primes.value_at_left] at he
  constructor
  · intro h
    specialize h ()
    change ellVal (groupRingEval _ (testElement _ D.idele D.a)) ≤ (D.Y ()).β + ε at h
    rwa [he, D.baseline] at h
  · intro h k
    cases k
    change ellVal (groupRingEval _ (testElement _ D.idele D.a)) ≤ (D.Y ()).β + ε
    rwa [he, D.baseline]


/-- The actual powered Galois character satisfies the complete small-twist predicate exactly
when its two local readings and its one group-ring test meet their budgets. -/
theorem measured_power (res : residueZero (D.T ()) D.primes.places) (z : D.primes.places → intQpBar 17)
    (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height+1) = 1) (j : ℕ) :
    IsSmallTwist D.T D.Y (1 / 6) D.primes.places ((D.polynomials.twist (ζ := z) hz) ^ j) ↔
      meetsBudgetAndTest D.a (z D.primes.left ^ j) (z D.primes.right ^ j) := by
  rw [same_smallTwist D.polynomials D.T (fun _ ↦ res), TwistPolynomials.twist_pow, D.measured_empty]
  rfl

/-- At level `17^(h+1)`, some assignment on this same two-place frame works for every power
from one through `m` if and only if `m < 17^h`. -/
theorem window_iff (res : residueZero (D.T ()) D.primes.places) (m : ℕ) :
    (∃ (z : D.primes.places → intQpBar 17) (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height+1) = 1),
      ∀ j ∈ Set.Icc 1 m, IsSmallTwist D.T D.Y (1 / 6) D.primes.places
        ((D.polynomials.twist (ζ := z) hz) ^ j)) ↔ m < 17 ^ height := by
  rw [← window_at_every_level D.order_a height m]
  constructor
  · rintro ⟨z, hz, all⟩
    exact ⟨z D.primes.left, z D.primes.right, Subtype.ext (hz _), Subtype.ext (hz _),
      fun j hj ↦ (D.measured_power res z hz j).1 (all j hj)⟩
  · rintro ⟨x, y, hx, hy, all⟩
    let z (v : D.primes.places) := if v.val = D.primes.first then x else y
    have hz (v : D.primes.places) : (z v : PadicAlgCl 17) ^ 17 ^ (height+1) = 1 := by
      by_cases he : v.val = D.primes.first
      · simpa [z, he] using congrArg Subtype.val hx
      · simpa [z, he] using congrArg Subtype.val hy
    refine ⟨z, hz, fun j hj ↦ (D.measured_power res z hz j).2 ?_⟩
    simpa [z, PairData.left, PairData.right, Ne.symm D.primes.distinct] using all j hj

/-- The first power that every bounded-order assignment fails. -/
theorem end_of_window (res : residueZero (D.T ()) D.primes.places) (z : D.primes.places → intQpBar 17)
    (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height+1) = 1) :
    ¬ IsSmallTwist D.T D.Y (1 / 6) D.primes.places
      ((D.polynomials.twist (ζ := z) hz) ^ (17 ^ height)) := by
  rw [D.measured_power res]
  apply fails_of_first_level
  · rw [← pow_mul, ← pow_succ]
    exact Subtype.ext (hz _)
  · rw [← pow_mul, ← pow_succ]
    exact Subtype.ext (hz _)


end Frame
end New.Selmer.DatumAudit.Cubic
