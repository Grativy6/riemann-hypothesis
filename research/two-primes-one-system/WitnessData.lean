import PlacePair
import TestSystem
import OrderCosts
import New.Congruences.Selmer.GeneralTheorem

noncomputable section

namespace New.Selmer.SupportAudit.Seventeen

open Finset MvPolynomial
open scoped NNReal ENNReal NNRat Classical

variable {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]

namespace PairData

variable {S : Finset (FinPlace E)} {height : ℕ} (B : PairData S height)

abbrev places : Finset (FinPlace E) := {B.first, B.second}

def left : B.places := ⟨B.first, by simp [places]⟩
def right : B.places := ⟨B.second, by simp [places]⟩

def data (v : B.places) : AuxPrimeData E (17 ^ (height + 1)) :=
  if v.val = B.first then B.leftData else B.rightData

lemma data_at (v : B.places) : IsAuxPrimeDataAt (placesDividing E 17) v.val (B.data v) := by
  by_cases h : v.val = B.first
  · simpa [data, h] using B.leftAt
  · have he : v.val = B.second := mem_singleton.1 ((mem_insert.1 v.property).resolve_left h)
    simpa [data, he, Ne.symm B.distinct] using B.rightAt

abbrev chars (v : B.places) := (B.data v).character

lemma value_at_left (z : B.places → intQpBar 17)
    (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height + 1) = 1) :
    pointChar B.chars (fun v ↦ (z v : PadicAlgCl 17)) hz B.leftData.tameGenerator = z B.left := by
  have other (u : B.places) (hu : u ≠ B.left) : B.chars u B.leftData.tameGenerator = 1 := by
    refine (B.data_at u).toIsFromU1.eq_one_of_mem_inertiaAbove _ ⟨B.first, ?_, B.leftData.place,
      B.leftAt.isPlaceOver, B.leftAt.tame_gen.1⟩
    have hne : B.first ≠ u.val := Subtype.coe_ne_coe.2 (Ne.symm hu)
    have hstar : star B.first ≠ u.val :=
      (ne_of_mem_of_not_mem u.property (B.auxiliary B.first B.left.property).2.2.1).symm
    simp [Set.conjClosure, hne, hstar]
  rw [pointChar_apply, Fintype.prod_eq_single B.left fun u hu ↦ by simp [other u hu]]
  have hone : B.chars B.left B.leftData.tameGenerator = Multiplicative.ofAdd 1 := by
    simpa [chars, data, left] using B.leftAt.tame_gen.2.1
  rw [hone, toAdd_ofAdd, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 (hz B.left), pow_one]

lemma fromU1 (z : B.places → intQpBar 17) (hz : ∀ v, (z v : PadicAlgCl 17) ^ 17 ^ (height + 1) = 1) :
    IsFromU1 (placesDividing E 17) (↑B.places : Set (FinPlace E))
      (pointChar B.chars (fun v ↦ (z v : PadicAlgCl 17)) hz) := by
  exact isFromU1_pointChar hz fun v _ ↦ (B.data_at v).toIsFromU1.mono (Set.singleton_subset_iff.2 v.property)

end PairData

/-- Two distinct auxiliary places, an independent anchor for the twisting character, and an
idele that reads the inertia generator at the first auxiliary place at every modulus. -/
structure Experiment (E : Type) [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
    (height : ℕ := 1) where
  anchor : Anchor E
  primes : PairData ({anchor.place} : Finset (FinPlace E)) height
  a : intQpBar 17
  b : intQpBar 17
  order_a : IsPrimitiveRoot a (17 ^ 1)
  order_b : IsPrimitiveRoot b (17 ^ (height + 1))
  idele : (𝔸f E)ˣ
  artin : artinMap Gal(Ω/E) idele = primes.leftData.tameGenerator

theorem exists_experiment (height : ℕ := 1) : Nonempty (Experiment E height) := by
  obtain ⟨A⟩ := exists_anchor (E := E)
  obtain ⟨B⟩ := exists_pair ({A.place} : Finset (FinPlace E)) height
  obtain ⟨a, ha⟩ := exists_isPrimitiveRoot_pow (ℓ := 17) 1
  obtain ⟨b, hb⟩ := exists_isPrimitiveRoot_pow (ℓ := 17) (height + 1)
  obtain ⟨y, hy⟩ : ∃ y : (𝔸f E)ˣ, artinMap Gal(Ω/E) y = B.leftData.tameGenerator :=
    artinMap_surjective Gal(Ω/E) _
  exact ⟨⟨A, B, a, b, ha, hb, y, hy⟩⟩

namespace Experiment

variable {height : ℕ} (D : Experiment E height)

abbrev S₀ : Finset (FinPlace E) := {D.anchor.place}
abbrev T (O : CoeffRing 17) (i : Empty) : SelmerDatum 17 D.S₀ D.anchor.g O.val Unit := i.elim

def Y (_ : Unit) : StickelbergerSystem 17 D.S₀ D.anchor.g :=
  testSystem D.anchor.character D.anchor.continuous D.anchor.detects D.S₀ D.primes.leftData.tameGenerator
    D.idele D.artin D.a (D.order_a.ne_one (by decide))

lemma beta : (D.Y ()).β = ellVal (1 - (D.a : PadicAlgCl 17)) :=
  beta_testSystem _ _ _ _ _ _ _ _ _

lemma baseline : (D.Y ()).β = ((1 / 16 : ℝ≥0) : ℝ≥0∞) := by
  rw [D.beta, ← depth17 D.order_a]
  apply ellVal_congr_norm
  exact norm_sub_rev _ _

abbrev polynomials (O : CoeffRing 17) : TwistPolynomials (D.T O) D.Y 4 (1 / 16) (height + 1) where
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

end Experiment
end New.Selmer.SupportAudit.Seventeen
