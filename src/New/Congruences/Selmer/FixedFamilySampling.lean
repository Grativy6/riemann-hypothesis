module

public import New.Congruences.Selmer.RootsOfUnity

/-!
# Sampling at the starting valuations for a fixed number of polynomials

The order bound may depend on the number of polynomials. With this quantifier order a common
torsion point can attain a valuation at most the starting valuation for each polynomial.

If an evaluation exceeds the Gauss valuation at the starting radius, the polynomial has a root
on the sampled shell. At half the valuation of this root, or below, the decrease in its Gauss
valuation pays for the next positive sampling allowance. Each unsuccessful stage therefore
accounts for a different polynomial. All stage bounds are chosen before the polynomials.
-/

@[expose] public section

noncomputable section

namespace New.Selmer

open Finset Polynomial
open scoped ENNReal NNReal NNRat Classical

variable {ℓ : ℕ} [ThePrime ℓ]

/-- A root whose valuation is between the specified lower bound and the starting radius. -/
private def hasRootInBand (a ρ : ℚ≥0) (g : (intQpBar ℓ)[X]) : Prop :=
  ∃ α ∈ g.roots, (a : ℝ≥0) ≤ ellVal α.val ∧ ellVal α.val ≤ (ρ : ℝ≥0)

private lemma hasRootInBand_of_le {a b ρ : ℚ≥0} {g : (intQpBar ℓ)[X]}
    (hab : b ≤ a) (h : hasRootInBand a ρ g) : hasRootInBand b ρ g := by
  obtain ⟨α, hα, lo, hi⟩ := h
  exact ⟨α, hα, (show ((b : ℝ≥0) : ℝ≥0∞) ≤ (a : ℝ≥0) by exact_mod_cast hab).trans lo, hi⟩

/-- On passing from ρ to r, the recorded root alone saves at least r in Gauss valuation. -/
private lemma gaussVal_add_le_of_root_in_band {a r ρ : ℚ≥0} {g : (intQpBar ℓ)[X]}
    (h : hasRootInBand a ρ g) (hr : r ≤ ρ) (ha : r + r ≤ a) :
    gaussVal r g + (r : ℝ≥0) ≤ gaussVal ρ g := by
  obtain ⟨α, hα, lo, hi⟩ := h
  obtain ⟨tail, roots⟩ := Multiset.exists_cons_of_mem hα
  have two : ((r : ℝ≥0) : ℝ≥0∞) + (r : ℝ≥0) ≤ ellVal α.val :=
    (show ((r : ℝ≥0) : ℝ≥0∞) + (r : ℝ≥0) ≤ (a : ℝ≥0) by exact_mod_cast ha).trans lo
  let rest (s : ℚ≥0) := (tail.map (fun β ↦ min (ellVal β.val) (s : ℝ≥0))).sum
  have hrest : rest r ≤ rest ρ := Multiset.sum_map_le_sum_map _ _ fun β _ ↦
    min_le_min_left (ellVal β.val) (by exact_mod_cast hr)
  rw [gaussVal_eq_add_sum_roots (ρ := r), gaussVal_eq_add_sum_roots (ρ := ρ), roots]
  simp only [Multiset.map_cons, Multiset.sum_cons, min_eq_right (le_self_add.trans two),
    min_eq_left hi]
  calc _ = gaussVal 0 g + ((((r : ℝ≥0) : ℝ≥0∞) + (r : ℝ≥0)) + rest r) := by dsimp [rest]; ac_rfl
    _ ≤ _ := add_le_add_right (add_le_add two hrest) _

/-- One stage lowers the sampling radius. Polynomials with a recorded root meet their starting
bound. Any polynomial missing that bound supplies a root for the following stages. -/
private lemma exists_root_sampling_stage {ρ a : ℚ≥0} (hρ : 0 < ρ) (ha : 0 < a) (B : ℝ≥0) :
    ∃ H : ℕ, ∃ b : ℚ≥0, 0 < b ∧ b ≤ a ∧
      ∀ (ι : Type) [Fintype ι] (g : ι → (intQpBar ℓ)[X]), (∑ i, gaussVal ρ (g i)) ≤ B →
        ∃ ζ : intQpBar ℓ, ζ ^ ℓ ^ H = 1 ∧ ellVal (ζ - 1).val ≤ (ρ : ℝ≥0) ∧
          (∀ i, hasRootInBand a ρ (g i) → ellVal ((g i).eval (ζ - 1)).val ≤ gaussVal ρ (g i)) ∧
          ∀ i, ¬ellVal ((g i).eval (ζ - 1)).val ≤ gaussVal ρ (g i) → hasRootInBand b ρ (g i) := by
  let r := min ρ a / 2
  have pos : 0 < r := half_pos (lt_min hρ ha)
  have hr : r ≤ ρ := (half_le_self (by positivity)).trans (min_le_left ..)
  have gap : r + r ≤ a := (add_halves _).le.trans (min_le_right ..)
  obtain ⟨H, sample⟩ := exists_rootsOfUnity_ellVal_eval_le_add (ℓ := ℓ) 1 pos B
    (show (0 : ℝ≥0) < (r : ℝ≥0) by exact_mod_cast pos)
  have rad_pos : 0 < rootRadius ℓ (H + 1) := inv_pos.2 (Nat.cast_pos.2 (totient_pow_pos _))
  refine ⟨H, min a (rootRadius ℓ (H + 1)), lt_min ha rad_pos, min_le_left .., ?_⟩
  intro ι _ g initial
  -- Start the positive-error sampler at points attaining the Gauss readings at radius r.
  choose u uval ueval using fun i ↦ exists_ellVal_eval_eq_gaussVal r (g i)
  let P (i : ι) : MvPolynomial Unit (intQpBar ℓ) := (g i).eval₂ MvPolynomial.C (MvPolynomial.X ())
  have eval_at (i : ι) (x : Unit → intQpBar ℓ) : MvPolynomial.eval x (P i) = (g i).eval (x ()) := by
    change (MvPolynomial.eval₂Hom (RingHom.id _) x) ((g i).eval₂ MvPolynomial.C _) = _
    rw [Polynomial.hom_eval₂]
    simp [Polynomial.eval₂_eq_eval_map]
  obtain ⟨z, power, far, each⟩ := sample Unit ι P (fun i _ ↦ u i) (by simp) (fun i _ ↦ (uval i).ge)
    (by simpa only [eval_at, ueval] using
      (sum_le_sum fun i _ ↦ gaussVal_mono hr (g i)).trans initial)
  have at_sample (i : ι) : ellVal ((g i).eval (z () - 1)).val ≤ gaussVal r (g i) + (r : ℝ≥0) := by
    simpa only [eval_at, ueval] using each i
  refine ⟨z (), power (), (far ()).trans (by exact_mod_cast hr),
    fun i mark ↦ (at_sample i).trans (gaussVal_add_le_of_root_in_band mark hr gap), ?_⟩
  -- A failure identifies a root on this exact shell.
  obtain ⟨k, kH, horder⟩ := (Nat.dvd_prime_pow (Fact.out : ℓ.Prime)).1
    (orderOf_dvd_of_pow_eq_one (power ()))
  obtain _ | n := k
  · have one := orderOf_eq_one_iff.1 (horder.trans (pow_zero ℓ))
    simpa [one, ellVal_zero] using far ()
  have prim : IsPrimitiveRoot (z ()) (ℓ ^ (n + 1)) := by
    simpa only [← horder] using IsPrimitiveRoot.orderOf (z ())
  have value := ellVal_sub_one_eq_rootRadius (by omega : 1 ≤ n + 1) prim
  have radius_le : rootRadius ℓ (n + 1) ≤ ρ := by
    have h := (far ()).trans (show ((r : ℝ≥0) : ℝ≥0∞) ≤ (ρ : ℝ≥0) by exact_mod_cast hr)
    rw [value] at h
    exact_mod_cast h
  have order_le : rootRadius ℓ (H + 1) ≤ rootRadius ℓ (n + 1) :=
    inv_anti₀ (Nat.cast_pos.2 (totient_pow_pos _))
      (Nat.cast_le.2 (strictMono_totient_pow_succ.monotone (by omega : n ≤ H)))
  intro i failed
  have nonempty : rootsOfValuation (g i) (rootRadius ℓ (n + 1)) ≠ 0 := by
    intro empty
    have eq := ellVal_eval_add_card_mul (g i) value
    simp only [empty, Multiset.card_zero, Nat.cast_zero, zero_mul, add_zero, Multiset.map_zero,
      Multiset.sum_zero] at eq
    exact failed (eq.le.trans (gaussVal_mono radius_le (g i)))
  obtain ⟨α, hα⟩ := Multiset.exists_mem_of_ne_zero nonempty
  obtain ⟨hroot, hval⟩ := Multiset.mem_filter.1 hα
  refine ⟨α, hroot, ?_, ?_⟩ <;> rw [hval]
  · exact_mod_cast (min_le_right a _).trans order_le
  · exact_mod_cast radius_le

private lemma pow_eq_one_at_larger_level {H J : ℕ} {ζ : intQpBar ℓ} (le : H ≤ J)
    (h : ζ ^ ℓ ^ H = 1) : ζ ^ ℓ ^ J = 1 := by
  rw [← Nat.add_sub_of_le le, pow_add, pow_mul, h, one_pow]

/-- With at most k polynomials still lacking a recorded root, k+1 stages suffice. -/
private lemma exists_exact_sampling_order {ρ : ℚ≥0} (hρ : 0 < ρ) (B : ℝ≥0) (k : ℕ) :
    ∀ a : ℚ≥0, 0 < a → ∃ H : ℕ,
      ∀ (ι : Type) [Fintype ι] (g : ι → (intQpBar ℓ)[X]) (U : Finset ι),
        U.card ≤ k → (∀ i ∉ U, hasRootInBand a ρ (g i)) → (∑ i, gaussVal ρ (g i)) ≤ B →
        ∃ ζ : intQpBar ℓ, ζ ^ ℓ ^ H = 1 ∧ ellVal (ζ - 1).val ≤ (ρ : ℝ≥0) ∧
          ∀ i, ellVal ((g i).eval (ζ - 1)).val ≤ gaussVal ρ (g i) := by
  induction k with
  | zero =>
    intro a ha
    obtain ⟨H, _, _, _, stage⟩ := exists_root_sampling_stage (ℓ := ℓ) hρ ha B
    refine ⟨H, ?_⟩
    intro ι _ g U card marks initial
    have empty := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero card)
    obtain ⟨ζ, power, far, safe, _⟩ := stage ι g initial
    exact ⟨ζ, power, far, fun i ↦ safe i (marks i (by simp [empty]))⟩
  | succ k ih =>
    intro a ha
    obtain ⟨H, b, hb, hba, stage⟩ := exists_root_sampling_stage (ℓ := ℓ) hρ ha B
    obtain ⟨J, next⟩ := ih b hb
    refine ⟨max H J, ?_⟩
    intro ι _ g U card marks initial
    obtain ⟨ζ, power, far, safe, locate⟩ := stage ι g initial
    by_cases done : ∀ i, ellVal ((g i).eval (ζ - 1)).val ≤ gaussVal ρ (g i)
    · exact ⟨ζ, pow_eq_one_at_larger_level (le_max_left ..) power, far, done⟩
    · obtain ⟨i, failed⟩ := not_forall.1 done
      have member : i ∈ U := by_contra fun absent ↦ failed (safe i (marks i absent))
      have fewer : (U.erase i).card ≤ k := by rw [card_erase_of_mem member]; omega
      have saved (j : ι) (hj : j ∉ U.erase i) : hasRootInBand b ρ (g j) := by
        by_cases eq : j = i
        · exact eq ▸ locate i failed
        · exact hasRootInBand_of_le hba (marks j (fun hU ↦ hj (mem_erase.2 ⟨eq, hU⟩)))
      obtain ⟨ξ, hξ, far', all⟩ := next ι g (U.erase i) fewer saved initial
      exact ⟨ξ, pow_eq_one_at_larger_level (le_max_right ..) hξ, far', all⟩

/-- Let `k` bound the number of integral polynomials. Each initial coordinate has valuation at
least `ρ > 0`, and the sum of the initial polynomial valuations is at most `B`. There is a
uniform order bound for roots of unity `ζ j` with `v(ζ j - 1) ≤ ρ` at which all polynomials
have valuation at most their initial values. The bound is uniform in the polynomials, degrees,
initial points and number of coordinates. -/
theorem exists_rootsOfUnity_fixed_family {ρ : ℚ≥0} (hρ : 0 < ρ) (B : ℝ≥0) (k : ℕ) :
    ∃ H : ℕ, ∀ (σ ι : Type) [Fintype σ] [Fintype ι] (P : ι → MvPolynomial σ (intQpBar ℓ))
      (x : ι → σ → intQpBar ℓ), Fintype.card ι ≤ k →
      (∀ i j, (ρ : ℝ≥0) ≤ ellVal (x i j).val) →
      (∑ i, ellVal (MvPolynomial.eval (x i) (P i)).val) ≤ B →
      ∃ ζ : σ → intQpBar ℓ, (∀ j, ζ j ^ ℓ ^ H = 1) ∧
        (∀ j, ellVal (ζ j - 1).val ≤ (ρ : ℝ≥0)) ∧
        ∀ i, ellVal (MvPolynomial.eval (fun j ↦ ζ j - 1) (P i)).val ≤
          ellVal (MvPolynomial.eval (x i) (P i)).val := by
  obtain ⟨H, chooseRoot⟩ := exists_exact_sampling_order (ℓ := ℓ) hρ B k ρ hρ
  refine ⟨H, ?_⟩
  intro σ ι _ _ P x size deep initial
  have update (y : ι → σ → intQpBar ℓ) (j : σ)
      (hy : ∀ i, (ρ : ℝ≥0) ≤ ellVal (y i j).val)
      (total : (∑ i, ellVal (MvPolynomial.eval (y i) (P i)).val) ≤ B) :
      ∃ ξ : intQpBar ℓ, ξ ^ ℓ ^ H = 1 ∧ ellVal (ξ - 1).val ≤ (ρ : ℝ≥0) ∧
        ∀ i, ellVal (MvPolynomial.eval (Function.update (y i) j (ξ - 1)) (P i)).val ≤
          ellVal (MvPolynomial.eval (y i) (P i)).val := by
    let g (i : ι) := freeCoordinate (y i) j (P i)
    have at_y (i : ι) : gaussVal ρ (g i) ≤ ellVal (MvPolynomial.eval (y i) (P i)).val := by
      simpa [g, eval_freeCoordinate] using gaussVal_le_eval (g i) (hy i)
    obtain ⟨ξ, power, far, each⟩ := chooseRoot ι g univ (by simpa using size) (by simp)
      ((sum_le_sum fun i _ ↦ at_y i).trans total)
    exact ⟨ξ, power, far, fun i ↦ by
      simpa only [g, eval_freeCoordinate] using (each i).trans (at_y i)⟩
  obtain ⟨ζ, power, far, each, _⟩ := exists_ellVal_eval_piecewise_of_update (δ := 0) P
    (fun y j hy total ↦ by
      obtain ⟨ξ, hξ, hfar, bound⟩ := update y j hy (by simpa using total)
      exact ⟨ξ, hξ, hfar, fun i ↦ by simpa using bound i,
        by simpa using sum_le_sum (s := univ) (fun i _ ↦ bound i)⟩) deep initial univ
  exact ⟨ζ, fun j ↦ power j (mem_univ _), fun j ↦ far j (mem_univ _),
    fun i ↦ by simpa only [piecewise_univ, ENNReal.coe_zero, mul_zero, add_zero] using each i⟩

end New.Selmer
