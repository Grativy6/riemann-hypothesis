import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic

noncomputable section
open Finset

namespace Hearthline.ShellIndices

/-- The number of unit residues at level k+1. -/
def width (p k : ℕ) := (p-1)*p^k

/-- Increasing list of the positive integers coprime to p, for p prime. -/
def exponent (p i : ℕ) := p*(i/(p-1)) + (i%(p-1)+1)

theorem width_pos {p : ℕ} (hp : 1 < p) (k : ℕ) : 0 < width p k :=
  Nat.mul_pos (by omega) (pow_pos (by omega) _)

private theorem digit_lt {p : ℕ} (hp : 1 < p) (i : ℕ) : i%(p-1)+1 < p := by
  have := Nat.mod_lt i (show 0 < p-1 by omega)
  omega

theorem exp_quot {p : ℕ} (hp : 1 < p) (i : ℕ) : exponent p i / p = i/(p-1) := by
  rw [exponent,Nat.mul_add_div (by omega),Nat.div_eq_of_lt (digit_lt hp i),Nat.add_zero]

theorem exp_rem {p : ℕ} (hp : 1 < p) (i : ℕ) : exponent p i % p = i%(p-1)+1 := by
  rw [exponent,Nat.mul_add_mod,Nat.mod_eq_of_lt (digit_lt hp i)]

theorem exp_coprime {p : ℕ} (hp : p.Prime) (i : ℕ) : (exponent p i).Coprime p :=
  (hp.coprime_iff_not_dvd.2 fun h ↦ by
    have eq := Nat.mod_eq_zero_of_dvd h
    rw [exp_rem hp.one_lt] at eq
    omega).symm

theorem exp_injective {p : ℕ} (hp : 1 < p) : Function.Injective (exponent p) := by
  intro i j eq
  have d := congrArg (· / p) eq
  have r := congrArg (· % p) eq
  simp only [exp_quot hp] at d
  simp only [exp_rem hp,Nat.add_right_cancel_iff] at r
  calc i = i%(p-1)+(p-1)*(i/(p-1)) := (Nat.mod_add_div ..).symm
    _ = j%(p-1)+(p-1)*(j/(p-1)) := by rw [r,d]
    _ = j := Nat.mod_add_div ..

theorem exp_lt {p n i : ℕ} (hp : 1 < p) (hi : i < width p n) : exponent p i < p^(n+1) := by
  have d : i/(p-1) < p^n := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [width,mul_comm] using hi)
  calc exponent p i < p * (i/(p-1)+1) := by
        rw [exponent,Nat.mul_add,Nat.mul_one];exact Nat.add_lt_add_left (digit_lt hp i) _
    _ ≤ p * p^n := Nat.mul_le_mul_left p d
    _ = _ := (pow_succ' ..).symm

theorem exp_shift {p : ℕ} (hp : 1 < p) (i k : ℕ) :
    exponent p (i+(p-1)*k) = exponent p i+p*k := by
  simp only [exponent,Nat.add_mul_div_left _ _ (show 0<p-1 by omega),Nat.add_mul_mod_self_left]
  ring

theorem exp_mod {p : ℕ} (hp : 1 < p) (n i : ℕ) :
    exponent p i % p^(n+1) = exponent p (i % width p n) := by
  have h := exp_shift hp (i%width p n) (p^n*(i/width p n))
  rw [← mul_assoc,← width,Nat.mod_add_div,← mul_assoc,← pow_succ'] at h
  rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (exp_lt hp (Nat.mod_lt _ (width_pos hp _)))]

theorem exp_congr_iff {p : ℕ} (hp : 1 < p) (n i j : ℕ) :
    exponent p i ≡ exponent p j [MOD p^(n+1)] ↔ i ≡ j [MOD width p n] := by
  change _ % _ = _ % _ ↔ _ % _ = _ % _
  rw [exp_mod hp,exp_mod hp,(exp_injective hp).eq_iff]

/-- Scaled pair distance off the diagonal. The summands are the costs of common
residue classes at every nonterminal depth. -/
def pair (p n i j : ℕ) := 1 + ∑ t ∈ range n, if i ≡ j [MOD width p t] then width p t else 0

theorem pair_comm (p n i j : ℕ) : pair p n i j = pair p n j i := by
  simp only [pair]
  congr 1
  exact sum_congr rfl fun t _ ↦ if_congr Nat.ModEq.comm rfl rfl

theorem sum_width {p : ℕ} (hp : 1 < p) (d : ℕ) :
    1 + ∑ t ∈ range d, width p t = p^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,← Nat.add_assoc,ih,width,pow_succ]
    calc p^d + (p-1)*p^d = p^d*((p-1)+1) := by ring
      _ = p^d*p := by rw [show p-1+1=p by omega]

/-- A monic polynomial with m roots on the shell incurs the following excess after
multiplication by the shell size. -/
def charge (p n m : ℕ) := ∑ t ∈ range n, width p t * (m/width p t)

theorem count_prefix {d : ℕ} (hd : 0 < d) (m j : ℕ) :
    ((range m).filter fun i ↦ i ≡ j [MOD d]).card =
      m/d + if j%d < m%d then 1 else 0 := by
  rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card m hd]

theorem count_erase_le {d : ℕ} (hd : 0 < d) {m j : ℕ} (hj : j ≤ m) :
    (((range (m+1)).erase j).filter fun i ↦ i ≡ j [MOD d]).card ≤ m/d := by
  have mem : j ∈ ((range (m+1)).filter fun i ↦ i ≡ j [MOD d]) := mem_filter.2 ⟨mem_range.2 (by omega),rfl⟩
  rw [Finset.filter_erase,card_erase_of_mem mem,count_prefix hd]
  by_cases k : d ∣ m+1
  · simp [Nat.mod_eq_zero_of_dvd k,Nat.succ_div_of_dvd k]
  · rw [Nat.succ_div_of_not_dvd k]; split <;> simp

theorem lower_prefix {p : ℕ} (hp : 1 < p) (n m j : ℕ) :
    m + charge p n m ≤ ∑ i ∈ range m, pair p n i j := by
  simp only [pair,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_id,charge,add_le_add_iff_left]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [← sum_filter,sum_const,nsmul_eq_mul,count_prefix (width_pos hp t)]
  simp only [Nat.cast_id]
  rw [Nat.mul_comm (m / width p t + _) (width p t)]
  exact Nat.mul_le_mul_left _ (Nat.le_add_right ..)

theorem upper_erase {p : ℕ} (hp : 1 < p) (n m j : ℕ) (hj : j ≤ m) :
    ∑ i ∈ (range (m+1)).erase j, pair p n i j ≤ m + charge p n m := by
  simp only [pair,sum_add_distrib,sum_const,card_erase_of_mem (mem_range.2 (by omega : j<m+1)),
    card_range,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,Nat.cast_id,charge,add_le_add_iff_left]
  rw [sum_comm]
  apply sum_le_sum
  intro t _
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ (count_erase_le (width_pos hp _) hj)

theorem exp_as_index {p : ℕ} (hp : 1 < p) (i : ℕ) :
    exponent p i = i+1+i/(p-1) := by
  have factor : p * (i/(p-1)) = (p-1)*(i/(p-1)) + i/(p-1) := by
    calc _ = ((p-1)+1) * (i/(p-1)) := by rw [show p-1+1=p by omega]
      _ = _ := by ring
  rw [exponent,factor]
  have := Nat.mod_add_div i (p-1)
  omega

theorem exp_strict {p : ℕ} (hp : 1 < p) : StrictMono (exponent p) := by
  intro i j h
  rw [exp_as_index hp,exp_as_index hp]
  have d : i/(p-1) ≤ j/(p-1) := Nat.div_le_div_right h.le
  omega

/-- For different indices, the scaled pair distance is one power of p. -/
theorem pair_is_power {p n i j : ℕ} (hp : p.Prime) (hij : i < j) (hj : j < width p n) :
    pair p n i j = p^(padicValNat p (exponent p j - exponent p i)) := by
  let : Fact p.Prime := ⟨hp⟩
  let k := exponent p j - exponent p i
  have less := exp_strict hp.one_lt hij
  have kn : k ≠ 0 := Nat.sub_ne_zero_of_lt less
  have klt : k < p^(n+1) := (Nat.sub_le ..).trans_lt (exp_lt hp.one_lt hj)
  let d := padicValNat p k
  have kd : p^d ∣ k := by
    rw [show d = multiplicity p k from Nat.padicValNat_def]
    exact pow_multiplicity_dvd p k
  have bound : d ≤ n := Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right hp.one_lt).1
    ((Nat.le_of_dvd (Nat.pos_of_ne_zero kn) kd).trans_lt klt))
  have hits (t : ℕ) : i ≡ j [MOD width p t] ↔ t < d := by
    rw [← exp_congr_iff hp.one_lt,Nat.modEq_iff_dvd' less.le]
    exact (multiplicity_dvd_iff_le kn).trans (by rw [show d = multiplicity p k from Nat.padicValNat_def]; omega)
  have filt : (range n).filter (fun t ↦ t < d) = range d := by
    ext v
    simp only [mem_filter,mem_range]
    omega
  change pair p n i j = p^d
  simp only [pair,hits,← sum_filter,filt,sum_width hp.one_lt]

end Hearthline.ShellIndices
