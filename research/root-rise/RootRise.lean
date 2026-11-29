/-
Christopher Daniel Pang and Hearthline, November 2026.
The weights and modular predecessor identity come from the community edition of
the RH proof, New.UpperBound.ElementaryDivisors.TwistingData, at
cb4b207b57223256f1a907213e5cbd0129ba128a.
-/
import New.UpperBound.ElementaryDivisors.TwistingData
import Mathlib.FieldTheory.Finite.GaloisField

open New

namespace HearthlineRootExample

variable {k N : ℕ} [NeZero N] {W R : Type} [CommRing W] [IsLocalRing W] [CommRing R]

noncomputable def rise (T : FrobeniusCycle N W R) (i s : ZMod N) (a b : Fin k) : ℝ :=
  T.defectWeight i a b (T.rootVar a b s) - T.defectWeight i a b (T.rootVar b a s)

/-- A mark that changes its Boolean label after one step rules out a one-letter cycle. -/
theorem two_le_length (T : FrobeniusCycle N W R) : 2 ≤ N := by
  by_contra! h
  have hN : N = 1 := by have := NeZero.ne N; omega
  subst N
  have flip := T.isEven_succ (0 : ZMod 1)
  rw [show (0 : ZMod 1) + 1 = 0 from Subsingleton.elim _ _] at flip
  cases h0 : T.isEven 0 <;> simp [h0] at flip

theorem twenty_five_le_card (T : FrobeniusCycle N W R) : 25 ≤ T.q := calc
  (25 : ℕ) = 5 ^ 2 := by norm_num
  _ ≤ T.P ^ 2 := Nat.pow_le_pow_left T.five_le_P _
  _ ≤ T.P ^ N := Nat.pow_le_pow_right (pow_pos T.prime.pos T.frobExp) (two_le_length T)

/-- The wrap at the marked letter and the ordinary steps have different numerators. -/
theorem rise_formula (T : FrobeniusCycle N W R) (i s : ZMod N) (a b : Fin k) :
    rise T i s a b = if a = b then 0 else if s = i then ((T.q : ℝ) + 1) / (T.q - 1)
      else 2 * (T.P : ℝ) ^ (s - i).val / (T.q - 1) := by
  by_cases hab : a = b
  · subst b; simp [rise]
  have huv : T.rootVar a b s ≠ T.rootVar b a s := by grind [FrobeniusCycle.rootVar]
  have h :
      rise T i s a b =
        ((T.P : ℝ) ^ (1 + (s - 1 - i).val) + (T.P : ℝ) ^ (s - i).val) / (T.q - 1) := by
    simp only [rise, FrobeniusCycle.defectWeight, FrobeniusCycle.rootVar_snd, ite_true,
      ite_eq_right huv, ite_eq_right huv.symm]
    ring
  rw [h, ite_eq_right hab, FrobeniusCycle.one_add_val_sub_one_sub]
  by_cases hsi : s = i
  · subst s; simp [FrobeniusCycle.q]
  · simp only [ite_eq_right hsi]; ring

/-- For distinct rows the maximum is reached at s = i. -/
theorem rise_le_at_mark (T : FrobeniusCycle N W R) (i s : ZMod N) (a b : Fin k) :
    rise T i s a b ≤ ((T.q : ℝ) + 1) / (T.q - 1) := by
  have hq : (0 : ℝ) < T.q - 1 := sub_pos.mpr T.one_lt_q
  rw [rise_formula]
  split
  · positivity
  split
  · rfl
  · apply div_le_div_of_nonneg_right _ hq.le
    have hp : (5 : ℝ) * (T.P : ℝ) ^ (s - i).val ≤ T.q := by
      exact_mod_cast T.five_mul_P_pow_le_q (s - i)
    linarith [show (0 : ℝ) ≤ T.P ^ (s - i).val by positivity]

theorem rise_at_mark (T : FrobeniusCycle N W R) (i : ZMod N) {a b : Fin k} (hab : a ≠ b) :
    rise T i i a b = ((T.q : ℝ) + 1) / (T.q - 1) := by simp [rise_formula, hab]

theorem rise_nonneg (T : FrobeniusCycle N W R) (i s : ZMod N) (a b : Fin k) :
    0 ≤ rise T i s a b := by
  rw [rise_formula]
  split
  · rfl
  split <;> exact div_nonneg (by positivity) (sub_nonneg.mpr T.one_lt_q.le)

/-- For distinct rows the marked letter determines precisely which slopes preserve the band. -/
theorem tilt_range_iff (T : FrobeniusCycle N W R) (i : ZMod N) {a b : Fin k}
    (hab : a ≠ b) (c : ℝ) :
    (∀ s : ZMod N, 1 - c * rise T i s a b ∈ Set.Icc (1 / 2 : ℝ) 1) ↔
      0 ≤ c ∧ c * (((T.q : ℝ) + 1) / (T.q - 1)) ≤ 1 / 2 := by
  have hp : 0 < ((T.q : ℝ) + 1) / (T.q - 1) := div_pos (by positivity) (sub_pos.mpr T.one_lt_q)
  constructor
  · intro h
    have hm := h i
    rw [rise_at_mark T i hab] at hm
    constructor
    · by_contra! hc
      linarith [mul_neg_of_neg_of_pos hc hp, hm.2]
    · linarith [hm.1]
  · rintro ⟨hc, hbound⟩ s
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (rise_le_at_mark T i s a b) hc],
      sub_le_self _ (mul_nonneg hc (rise_nonneg T i s a b))⟩

theorem rise_le_thirteen_twelfths (T : FrobeniusCycle N W R) (i s : ZMod N) (a b : Fin k) :
    rise T i s a b ≤ 13 / 12 := by
  refine (rise_le_at_mark T i s a b).trans ((div_le_iff₀ (sub_pos.mpr T.one_lt_q)).mpr ?_)
  have hq : (25 : ℝ) ≤ T.q := by exact_mod_cast twenty_five_le_card T
  linarith

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private abbrev F := GaloisField 5 2

/-- A two-letter cycle over the field of 25 elements, alternating identity and Frobenius. -/
private noncomputable def cycle25 : FrobeniusCycle 2 F F where
  p := 5
  frobExp := 1
  embedding s := if s = 0 then RingHom.id F else frobenius F 5
  isEven s := decide (s = 0)
  sqrtPrime := 0
  prime := by decide
  five_le_P := by decide
  sqrtPrime_sq := (zero_pow (by decide : 2 ≠ 0)).trans (CharP.cast_eq_zero F 5).symm
  frobenius_congr := by
    intro s x
    let : Fintype F := Fintype.ofFinite F
    have hcard : Fintype.card F = 25 := by
      rw [← Nat.card_eq_fintype_card]
      exact GaloisField.card 5 2 (by decide)
    have hx : x ^ 25 = x := by simpa only [hcard] using FiniteField.pow_card x
    have hturn : (1 : ZMod 2) + 1 = 0 := by decide
    have hs : ∀ j : ZMod 2, j = 0 ∨ j = 1 := by decide
    rcases hs s with rfl | rfl
    · simp [frobenius_def]
    · rw [hturn]
      norm_num [frobenius_def, ← pow_mul, hx]
  isEven_succ := by decide
  card_residueField := by
    let e := Equiv.ofBijective (IsLocalRing.residue F)
      ⟨(IsLocalRing.residue F).injective, IsLocalRing.residue_surjective⟩
    exact (Nat.card_congr e.symm).trans (GaloisField.card 5 2 (by decide))

/-- The universal upper limit is attained by an actual cycle. -/
example : rise cycle25 0 0 (0 : Fin 2) 1 = 13 / 12 := by
  rw [rise_at_mark _ _ (by decide)]
  norm_num [FrobeniusCycle.q, FrobeniusCycle.P, cycle25]

/-- The other letter of that cycle has a smaller rise. -/
example : rise cycle25 0 1 (0 : Fin 2) 1 = 5 / 12 := by
  rw [rise_formula]
  have hval : (1 : ZMod 2).val = 1 := by decide
  norm_num [FrobeniusCycle.q, FrobeniusCycle.P, cycle25, hval]

end HearthlineRootExample
