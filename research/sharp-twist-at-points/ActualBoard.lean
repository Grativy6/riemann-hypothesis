import FiniteBoard
import ScalarLength
import New.Congruences.Selmer.Line
import Mathlib.Algebra.MvPolynomial.Equiv

noncomputable section
open New New.Selmer Module IsDiscreteValuationRing Polynomial
open Hearthline.CyclicDatum Hearthline.MarkedTwist Hearthline.ScalarLength
open Hearthline.FiniteBoard Hearthline.SharpAtPoints

namespace Hearthline.ActualBoard

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
local instance : DVR D := { (inferInstance : IsDomain D), (inferInstance : IsDiscreteValuationRing D) with }

abbrev family (d : Datum) (M : ℕ) (t : D) :=
  selmerAtPoint 17 M (fun _ : Unit ↦ d.char) (1 : G →* Matrix Unit Unit D)
    places (relations D d) (RingHom.id D) (fun _ ↦ t)

def earns (d : Datum) (M : ℕ) (S : Set D) (P : MvPolynomial Unit D) : Prop :=
  BoundsSelmer 17 M (fun _ : Unit ↦ d.char) (1 : G →* Matrix Unit Unit D) places (relations D d) P ∧
  ∀ t ∈ S, addVal D (P.eval fun _ ↦ t) = length D (family d M t)

private theorem transport {R O : Type} [CommRing R] [CommRing O] (P : MvPolynomial Unit R)
    (e : R →+* O) (t : O) :
    ((MvPolynomial.uniqueAlgEquiv R Unit P).map e).eval t = P.eval₂ e (fun _ ↦ t) := by
  rw [Polynomial.eval_map]
  change ((Polynomial.eval₂RingHom e t).comp (MvPolynomial.uniqueAlgEquiv R Unit).toRingHom) P =
    (MvPolynomial.eval₂Hom e (fun _ ↦ t)) P
  apply RingHom.congr_fun _ P
  ext i
  · change Polynomial.eval₂ e t (MvPolynomial.eval₂ C (fun _ : Unit ↦ X) (MvPolynomial.C i)) =
      MvPolynomial.eval₂ e (fun _ : Unit ↦ t) (MvPolynomial.C i)
    simp
  · change Polynomial.eval₂ e t (MvPolynomial.eval₂ C (fun _ : Unit ↦ X) (MvPolynomial.X i)) =
      MvPolynomial.eval₂ e (fun _ : Unit ↦ t) (MvPolynomial.X i)
    simp

theorem measured (d : Datum) (M : ℕ) (hm : M ≤ 2) (t : D) :
    length D (family d M t) = reading ((17:D)^M) t :=
  selmer_length d (RingHom.id D) t M hm

/-- The bound in the project quantifies over every coefficient homomorphism into any
characteristic-zero DVR. Divisibility of the constant coefficient persists under them all. -/
theorem earns_iff (d : Datum) (M : ℕ) (hm : M ≤ 2) (S : Set D) (P : MvPolynomial Unit D) :
    earns d M S P ↔ sharpOn ((17:D)^M) S (MvPolynomial.uniqueAlgEquiv D Unit P) := by
  let Q := MvPolynomial.uniqueAlgEquiv D Unit P
  have val (t : D) : Q.eval t = P.eval fun _ ↦ t := by
    simpa [Q] using transport P (RingHom.id D) t
  constructor
  · rintro ⟨bound,exactAt⟩
    refine ⟨fun t ↦ ?_,fun t ht ↦ ?_⟩
    · rw [← measured d M hm t,val]
      exact bound D (RingHom.id D) (fun _ ↦ t)
    · rw [← measured d M hm t,val]
      exact exactAt t ht
  · rintro ⟨bound,exactAt⟩
    refine ⟨?_,fun t ht ↦ ?_⟩
    · intro O _ _ _ e x
      have shape : x = fun _ ↦ x () := funext fun i ↦ by cases i; rfl
      rw [shape]
      change length O (selmerAtPoint 17 M (fun _ : Unit ↦ d.char) (fun _ : G ↦ (1 : Matrix Unit Unit D))
        places (relations D d) e (fun _ ↦ x ())) ≤ _
      rw [selmer_length d e (x ()) M hm,← transport]
      have coeff : (17:O)^M ∣ (Q.map e).coeff 0 := by
        simpa only [Polynomial.coeff_map,map_pow,map_ofNat] using map_dvd e ((bounds_iff _ _).1 bound)
      exact (bounds_iff _ _).2 coeff (x ())
    · rw [← val,measured d M hm t]
      exact exactAt t ht

/-- Seventeen prescribed 17-adic points admit one globally bounding, simultaneously
sharp polynomial in the original one-variable twist. The indicated eighteen do not. -/
theorem exact_board_size (d : Datum) :
    (∀ S : Finset D, S.card ≤ 17 → ∃ P, earns d 2 (S : Set D) P) ∧
      board.card = 18 ∧ ¬∃ P, earns d 2 (board : Set D) P := by
  refine ⟨fun S cap ↦ ?_,card_board,?_⟩
  · obtain ⟨Q,hQ⟩ := seventeen_suffice S cap
    refine ⟨(MvPolynomial.uniqueAlgEquiv D Unit).symm Q, (earns_iff _ _ (by decide) _ _).2 ?_⟩
    rw [AlgEquiv.apply_symm_apply]
    exact hQ
  · rintro ⟨P,hP⟩
    exact no_polynomial_on_board ⟨_,((earns_iff _ _ (by decide) _ _).1 hP).2⟩

/-- One level earlier every point of this same 17-adic ring can share one polynomial. -/
theorem one_level (d : Datum) : ∃ P, earns d 1 Set.univ P := by
  refine ⟨(MvPolynomial.uniqueAlgEquiv D Unit).symm (C 17 + X^2), (earns_iff _ _ (by decide) _ _).2 ?_⟩
  simp only [AlgEquiv.apply_symm_apply,pow_one]
  apply square_choice
  · intro h
    exact (by norm_num : (1 : ℕ∞) ≠ 0) (v17.symm.trans (addVal_eq_zero_iff.2 h))
  · intro x _
    by_cases u : IsUnit x
    · exact Or.inl u
    · apply Or.inr
      have mem := (IsLocalRing.mem_maximalIdeal x).2 u
      simpa [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] using mem

/-- Equality at the threshold is insufficient even for the actual Galois module.
At the first power, the untwisted finite length is one and the divisible length is two. -/
theorem strict_threshold (d : Datum) :
    length D (family d 1 0) = 1 ∧ length D (system d (RingHom.id D) 0 (DivisibleQuot D)) = 2 := by
  constructor
  · rw [measured d 1 (by decide),reading,pow_one,addVal_zero,min_eq_left le_top,v17]
  · rw [divisible_at_zero]
    have eq : (289 : D) = (17:D)^2 := by norm_num
    rw [eq,v289]

end Hearthline.ActualBoard
