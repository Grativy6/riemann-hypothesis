import FamilyBudget
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Finset Filter New New.Selmer Hearthline.ShellIndices Hearthline.CyclotomicNodes
open Hearthline.ShellSampling Hearthline.FamilyBudget
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.ZeroBudget

variable {p : ℕ} [ThePrime p]

theorem rootRadius_pos (n : ℕ) : 0 < (rootRadius p (n+1) : ℝ≥0) := by
  have q : (0:ℚ≥0) < rootRadius p (n+1) := inv_pos.2 (Nat.cast_pos.2 (totient_pow_pos _))
  exact_mod_cast q

private theorem first_le_width (n : ℕ) : p-1 ≤ width p n := by
  exact Nat.le_mul_of_pos_right _ (pow_pos (Fact.out : p.Prime).pos n)

/-- Without any loss allowance, exactly the first p-1 marks can block one shell. -/
theorem good_zero_iff (n m : ℕ) : good p n m 0 ↔ m < p-1 := by
  have hp : p.Prime := Fact.out
  have ap : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  constructor
  · rintro ⟨room,free⟩
    cases n with
    | zero => simpa [width] using room
    | succ n =>
      by_contra! many
      have component : width p 0*(m/width p 0) ≤ charge p (n+1) m :=
        single_le_sum (f := fun t ↦ width p t*(m/width p t)) (fun _ _ ↦ Nat.zero_le _) (mem_range.2 (by omega))
      have positive : 0 < charge p (n+1) m := lt_of_lt_of_le
        (Nat.mul_pos ap (Nat.div_pos many ap)) (by simpa [width] using component)
      exact free.not_gt (mul_pos (Nat.cast_pos.2 positive) (rootRadius_pos _))
  · intro small
    have zero : charge p n m = 0 := sum_eq_zero fun t _ ↦ by
      rw [Nat.div_eq_of_lt (small.trans_le (first_le_width t)),mul_zero]
    exact ⟨small.trans_le (first_le_width n),by simp [excess,ShellSampling.mass,zero]⟩

theorem first_zero (n : ℕ) : firstFailure p n 0 = p-1 :=
  le_antisymm (failure_le (fun h ↦ (lt_irrefl _) ((good_zero_iff _ _).1 h)))
    (le_of_not_gt (fun h ↦ failure_bad p n 0 ((good_zero_iff _ _).2 h)))

def ratio (p : ℕ) : ℝ≥0 := (p:ℝ≥0)⁻¹

theorem ratio_pos : (0:ℝ≥0) < ratio p := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)
theorem ratio_lt_one : ratio p < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem zero_mass (n : ℕ) : mass p n (firstFailure p n 0) = ratio p^n := by
  have hp : p.Prime := Fact.out
  have ha : (p:ℝ≥0)-1 ≠ 0 := (tsub_pos_of_lt (Nat.one_lt_cast.2 hp.one_lt)).ne'
  rw [first_zero,ShellSampling.mass,rootRadius,Nat.totient_prime_pow_succ hp,NNRat.cast_inv,NNRat.cast_natCast,
    Nat.cast_mul,Nat.cast_pow]
  simp [ratio,mul_inv_rev,ha]

def window (N L : ℕ) := (range L).image (N+·)
def limit (p N : ℕ) := ratio p^N * (1-ratio p)⁻¹

theorem window_mem {N L n : ℕ} : n ∈ window N L ↔ N ≤ n ∧ n < N+L := by
  simp only [window,mem_image,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩;omega
  · rintro ⟨lo,hi⟩;exact ⟨n-N,by omega,by omega⟩

theorem window_total (N L : ℕ) :
    threshold p (window N L) 0 = ratio p^N * ∑ i ∈ range L, ratio p^i := by
  rw [threshold,window,sum_image (fun _ _ _ _ eq ↦ Nat.add_left_cancel eq),mul_sum]
  exact sum_congr rfl fun i _ ↦ by rw [zero_mass,pow_add]

theorem window_lt_limit (N L : ℕ) : threshold p (window N L) 0 < limit p N := by
  rw [window_total,limit]
  exact mul_lt_mul_of_pos_left (geom_sum_lt ratio_pos.ne' ratio_lt_one L) (pow_pos ratio_pos _)

theorem exists_window (N : ℕ) {B : ℝ≥0} :
    (∃ L, B < threshold p (window N L) 0) ↔ B < limit p N := by
  constructor
  · rintro ⟨L,h⟩;exact h.trans (window_lt_limit ..)
  · intro h
    have cv : Tendsto (fun L ↦ ratio p^N * ∑ k ∈ range L, ratio p^k) atTop (nhds (limit p N)) :=
      (NNReal.hasSum_geometric ratio_lt_one).tendsto_sum_nat.const_mul _
    obtain ⟨L,hL⟩ := (cv.eventually (eventually_gt_nhds h)).exists
    exact ⟨L,by rwa [window_total]⟩

theorem threshold_lt_limit {N : ℕ} (K : Finset ℕ) (inside : ∀ n ∈ K, N ≤ n) :
    threshold p K 0 < limit p N := by
  have cover : K ⊆ window N (K.sup id+1) := fun n hn ↦ window_mem.2
    ⟨inside _ hn, by have h := Finset.le_sup (f := id) hn;change n ≤ K.sup id at h;omega⟩
  exact (sum_le_sum_of_subset_of_nonneg cover (fun _ _ _ ↦ zero_le)).trans_lt (window_lt_limit ..)

/-- N is the first admissible exponent index, so the actual root order begins at p^(N+1). -/
theorem first_admissible {ρ : ℚ≥0} (pos : 0 < ρ) :
    ∃ N : ℕ, ∀ n, rootRadius p (n+1) ≤ ρ ↔ N ≤ n := by
  obtain ⟨h,hh⟩ := ((eventually_rootRadius_le (ℓ := p) pos).and (eventually_ge_atTop 1)).exists
  obtain ⟨j,rfl⟩ : ∃ j, h=j+1 := Nat.exists_eq_add_of_le' hh.2
  have ex : ∃ n : ℕ, rootRadius p (n+1) ≤ ρ := ⟨j,hh.1⟩
  refine ⟨Nat.find ex, fun n ↦ ⟨fun hn ↦ Nat.find_min' ex hn,fun hn ↦ ?_⟩⟩
  have anti : rootRadius p (n+1) ≤ rootRadius p (Nat.find ex+1) := by
    unfold rootRadius
    exact inv_anti₀ (Nat.cast_pos.2 (totient_pow_pos _)) (Nat.cast_le.2 (strictMono_totient_pow_succ.monotone hn))
  exact anti.trans (Nat.find_spec ex)

end Hearthline.ZeroBudget
