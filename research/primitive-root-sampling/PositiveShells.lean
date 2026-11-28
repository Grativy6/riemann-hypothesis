import UniformEndpoint

noncomputable section
open Finset New New.Selmer Polynomial Hearthline.ShellIndices Hearthline.CyclotomicNodes
open Hearthline.ShellSampling Hearthline.FamilyBudget Hearthline.CoordinateTransfer
open Hearthline.UniformEndpoint
open scoped ENNReal NNReal NNRat Classical

namespace Hearthline.PositiveShells

variable {p : ℕ} [ThePrime p]

theorem full_mass (n : ℕ) : ShellSampling.mass p n (width p n) = 1 := by
  have prime : p.Prime := Fact.out
  have num : width p n = Nat.totient (p^(n+1)) := by rw [Nat.totient_prime_pow_succ prime,width,mul_comm]
  have live : (Nat.totient (p^(n+1)) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (totient_pow_pos _).ne'
  simp only [ShellSampling.mass,num,rootRadius,NNRat.cast_inv,NNRat.cast_natCast,mul_inv_cancel₀ live]

theorem charge_le (p n m : ℕ) : charge p n m ≤ n*m := by
  calc _ ≤ ∑ _ ∈ range n, m := sum_le_sum fun t _ ↦ by
         rw [mul_comm]
         exact Nat.div_mul_le_self ..
    _ = _ := by simp

/-- A harmonic lower bound on the exact blocking cost. Any positive tolerance buys
uniform success on a finite collection of shells, irrespective of family size. -/
theorem harmonic_floor (n : ℕ) (δ : ℝ≥0) :
    min δ 1 / ((n:ℝ≥0)+2) ≤ ShellSampling.mass p n (firstFailure p n δ) := by
  let m := firstFailure p n δ
  by_cases full : m = width p n
  · change _ ≤ ShellSampling.mass p n m
    rw [full,full_mass]
    exact (div_le_one (by positivity)).2 ((min_le_right ..).trans ((by norm_num : (1:ℝ≥0) ≤ 2).trans le_add_self))
  · have room : m < width p n := lt_of_le_of_ne (failure_le_width ..) full
    have high : δ < excess p n m := lt_of_not_ge fun e ↦ failure_bad p n δ ⟨room,e⟩
    have upper : excess p n m ≤ n*ShellSampling.mass p n m := by
      simp only [excess,ShellSampling.mass,← mul_assoc,← Nat.cast_mul]
      exact mul_le_mul_left (Nat.cast_le.2 (charge_le p n m)) _
    apply (div_le_iff₀ (by positivity)).2
    calc min δ 1 ≤ δ := min_le_left ..
      _ ≤ n*ShellSampling.mass p n m := high.le.trans upper
      _ ≤ _ := by rw [mul_comm];gcongr;exact le_self_add

theorem positive_window {ρ : ℚ≥0} (hρ : 0 < ρ) (B : ℝ≥0) {δ : ℝ≥0} (pos : 0 < δ) :
    ∃ H, B < threshold p (candidates p ρ H) δ := by
  obtain ⟨H,h⟩ := exists_lt_mul_sum_radiusExponents (ℓ := p) hρ B (lt_min pos zero_lt_one)
  let K := candidates p ρ H
  have shift : radiusExponents p ρ H = K.image Nat.succ := by
    ext k
    rw [mem_radiusExponents,mem_image]
    constructor
    · rintro ⟨one,up,r⟩
      obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := Nat.exists_eq_add_of_le' one
      exact ⟨j,mem_filter.2 ⟨mem_range.2 up,r⟩,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨by omega,mem_range.1 (mem_filter.1 hj).1,(mem_filter.1 hj).2⟩
  refine ⟨H,h.trans_le ?_⟩
  rw [shift,sum_image (fun _ _ _ _ eq ↦ Nat.succ.inj eq),mul_sum]
  exact sum_le_sum fun n _ ↦ by simpa [Nat.cast_succ,div_eq_mul_inv,add_assoc,one_add_one_eq_two] using harmonic_floor (p := p) n δ

/-- An independent starting oracle for the finite-family proof. Only the harmonic
divergence and the interpolated one-shell price are needed here. -/
theorem positive_stage {ρ : ℚ≥0} (hρ : 0 < ρ) (B : ℝ≥0) {δ : ℝ≥0} (pos : 0 < δ) :
    ∃ H : ℕ, ∀ (ι : Type) [Fintype ι] (g : ι → (intQpBar p)[X]),
      (∑ i, gaussVal ρ (g i)) ≤ B → ∃ ζ : intQpBar p, ζ^(p^H)=1 ∧ ellVal (ζ-1).val ≤ (ρ:ℝ≥0) ∧
        ∀ i, ellVal ((g i).eval (ζ-1)).val ≤ gaussVal ρ (g i)+δ := by
  obtain ⟨H,enough⟩ := positive_window (p := p) hρ B pos
  let K := candidates p ρ H
  have allow (n : ℕ) (hn : n ∈ K) := (mem_filter.1 hn).2
  refine ⟨H,?_⟩
  intro ι _ g init
  have joint : gaussVal ρ (∏ i,g i) ≤ B := by rwa [gaussVal_prod]
  obtain ⟨n,hn,ζ,pr,hit⟩ := select_poly K allow enough _ joint
  have exactval := ellVal_sub_one_eq_rootRadius (show 1≤n+1 by omega) pr
  have mono (i : ι) := gaussVal_mono (allow n hn) (g i)
  have finite := ne_top_of_le_ne_top ENNReal.coe_ne_top ((sum_le_sum fun i _ ↦ mono i).trans init)
  rw [eval_prod,ellVal_prod,gaussVal_prod] at hit
  have all := le_add_of_sum_le_sum_add (fun i ↦ gaussVal_le_eval (g i) exactval.ge) finite hit
  exact ⟨ζ,lift_order (mem_range.1 (mem_filter.1 hn).1) pr.pow_eq_one,
    exactval.le.trans (by exact_mod_cast allow n hn),fun i ↦ (all i).trans (add_le_add_left (mono i) _)⟩

end Hearthline.PositiveShells
