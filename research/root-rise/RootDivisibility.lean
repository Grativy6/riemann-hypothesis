/-
The minimum-term and divisibility arguments in this file are adapted from
leanprover-community/riemann-hypothesis at
cb4b207b57223256f1a907213e5cbd0129ba128a, under Apache-2.0.
The parent checkout carries its LICENSE, NOTICE and ATTRIBUTION.md.
The source modules are New.UpperBound.ElementaryDivisors.RootLemma and Edges.
The change substitutes the sharp two-letter weight bound from RootRise.
-/
import New.UpperBound.ElementaryDivisors.Edges
import New.UpperBound.ElementaryDivisors.RootLemma
import RootRise

namespace HearthlineRootExample

open New New.FrobeniusCycle MvPolynomial Matrix Finsupp SetLike Nat Ideal.Quotient
  New.IsRealFiltration AddSubgroup

variable {R W : Type} {N k : ℕ} [CommRing R] [CommRing W] [IsLocalRing W] [NeZero N]

/-- Sum the change in variable weights over the exponents of a monomial. -/
lemma weight_sub_scaled (T : FrobeniusCycle N W R) {a a' : Fin k}
    (i : ZMod N) (depth : Fin k × ZMod N → ℝ) (α : Fin k × ZMod N →₀ ℕ) (d : ℝ) :
    weight (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / d) α =
      weight depth α - weight (T.defectWeight i a a') α / d := by
  simp only [weight_eq_sum, nsmul_eq_mul, mul_sub, mul_div, Finset.sum_sub_distrib,
    ← Finset.sum_div]

/-- Dividing the defect by twice the largest rise leaves at least half a unit of depth. -/
noncomputable def defectPerPower (T : FrobeniusCycle N W R) : ℝ :=
  2 * (((T.q : ℝ) + 1) / (T.q - 1))

lemma defectPerPower_pos (T : FrobeniusCycle N W R) : 0 < defectPerPower T := by
  unfold defectPerPower
  exact mul_pos (by norm_num) (div_pos (by positivity) (sub_pos.mpr T.one_lt_q))

lemma defectPerPower_le (T : FrobeniusCycle N W R) : defectPerPower T ≤ 13 / 6 := by
  have hq : (25 : ℝ) ≤ T.q := by exact_mod_cast twenty_five_le_card T
  have hratio : ((T.q : ℝ) + 1) / (T.q - 1) ≤ 13 / 12 :=
    (div_le_iff₀ (sub_pos.mpr T.one_lt_q)).mpr (by linarith)
  unfold defectPerPower
  linarith

/-- For this cycle the depth filtration can spend (q−1)/(2(q+1)) of the defect. -/
theorem mem_tilted_filtration (T : FrobeniusCycle N W R)
    {a a' : Fin k} (i : ZMod N) {depth : Fin k × ZMod N → ℝ}
    (h_step : ∀ s : ZMod N, depth (T.rootVar a a' s) - depth (T.rootVar a' a s) = 1)
    {v₀ : ℝ} {f : MvPolynomial (Fin k × ZMod N) R}
    (hf : ∀ g ∈ rootSL W a a', T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) depth
      v₀) :
    f ∈ gaussFiltration (adicFiltration T.sqrtPrime)
      (fun x : Fin k × ZMod N ↦ depth x - T.defectWeight i a a' x / defectPerPower T) v₀ := by
  have ha : a ≠ a' := by
    rintro rfl
    have h := h_step i
    simp at h
  have hd := defectPerPower_pos T
  -- Suppose some translate has a
  -- term whose order plus `ω`-weight is below `v₀`, and take a least such term. By
  -- `defect_nonpos_of_extreme_term` its defect is at most `0`, so its order plus depth is below
  -- `v₀` as well, against the hypothesis.
  set ω : Fin k × ZMod N → ℝ := fun x ↦ depth x - T.defectWeight i a a' x / defectPerPower T
  have ω_step (s : ZMod N) : ω (T.rootVar a a' s) - ω (T.rootVar a' a s) ∈ Set.Icc 2⁻¹ 1 := by
    have hhi := rise_le_at_mark T i s a a'
    have hhalf : rise T i s a a' / defectPerPower T ≤ 2⁻¹ := by
      apply (div_le_iff₀ hd).mpr
      unfold defectPerPower
      linarith
    have hnonneg : 0 ≤ rise T i s a a' / defectPerPower T :=
      div_nonneg (rise_nonneg T i s a a') hd.le
    unfold rise at hhalf hnonneg
    have h_diff : ω (T.rootVar a a' s) - ω (T.rootVar a' a s) =
        1 - (T.defectWeight i a a' (T.rootVar a a' s) -
          T.defectWeight i a a' (T.rootVar a' a s)) / defectPerPower T := by
      simp only [ω, sub_div]
      linarith [h_step s]
    rw [h_diff]
    exact ⟨by linarith, by linarith⟩
  -- `(α, l) ∈ low`: in some translate the term at `α` has order at most `l`, and `l + ω · α < v₀`.
  let low : Set ((Fin k × ZMod N →₀ ℕ) × ℕ) := {x | x.2 + weight ω x.1 < v₀ ∧
    ∃ g ∈ rootSL W a a', ¬T.sqrtPrime ^ (x.2 + 1) ∣ (T.polyAction g f).coeff x.1}
  -- A lower bound `t ≤ v₀` for `l + ω · α` on `low` is a level of all translates.
  have mem_of_forall {t : ℝ} (ht : t ≤ v₀) (h_low : ∀ x ∈ low, t ≤ x.2 + weight ω x.1)
      {g : GL (Fin k) W} (hg : g ∈ rootSL W a a') :
      T.polyAction g f ∈ gaussFiltration (adicFiltration T.sqrtPrime) ω t := by
    intro α
    by_contra h_not
    obtain ⟨l, hl⟩ : ∃ l : ℕ, ⌈t - weight ω α⌉₊ = l + 1 :=
      exists_eq_succ_of_ne_zero fun h_zero ↦ h_not (by
        simp only [adicFiltration, h_zero, pow_zero, isUnit_one, IsUnit.dvd, Set.ofPred_true,
          AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_univ])
    have h_lt : l < t - weight ω α := lt_ceil.1 (by lia)
    linarith [h_low (α, l) ⟨by linarith, g, hg, by
      simpa only [adicFiltration, hl, AddSubgroup.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq] using h_not⟩]
  suffices h_empty : ¬low.Nonempty by
    simpa only [map_one, AlgHom.one_apply] using
      mem_of_forall le_rfl (fun x hx ↦ absurd ⟨x, hx⟩ h_empty) (one_mem _)
  intro h_ne
  -- The degree of `f` bounds `α`, and `v₀` bounds `l`.
  have h_finite : low.Finite := by
    refine ((finite_of_degree_le f.totalDegree).biUnion fun α _ ↦
      (Set.finite_singleton α).prod (Set.finite_Iio ⌈v₀ - weight ω α⌉₊)).subset ?_
    rintro ⟨α, l⟩ ⟨h_lt, g, -, h_not⟩
    have h_degree : α.degree ≤ f.totalDegree :=
      (le_totalDegree (MvPolynomial.mem_support_iff.2 fun h_zero ↦
        h_not (by simp only [h_zero, dvd_zero]))).trans (T.totalDegree_polyAction_le g f)
    exact Set.mem_biUnion h_degree ⟨rfl, lt_ceil.2 (by linarith)⟩
  obtain ⟨⟨α, l⟩, ⟨h_lt, g₀, hg₀, h_not⟩, h_min⟩ :
      ∃ x ∈ low, ∀ y ∈ low, x.2 + weight ω x.1 ≤ y.2 + weight ω y.1 :=
    Set.exists_min_image low _ h_finite h_ne
  have h_defect : weight (T.defectWeight i a a') α ≤ 0 :=
    T.defect_nonpos_of_extreme_term i ha ω_step
      (fun g hg ↦ by
        simpa only [map_mul, AlgHom.mul_apply] using mem_of_forall h_lt.le h_min (mul_mem hg hg₀))
      h_not
  have h_weight : weight ω α = weight depth α - weight (T.defectWeight i a a') α / defectPerPower T :=
    weight_sub_scaled T i depth α (defectPerPower T)
  have hgain : weight (T.defectWeight i a a') α / defectPerPower T ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg h_defect hd.le
  have h_depth : l < v₀ - weight depth α := by linarith
  exact h_not ((pow_dvd_pow _ (lt_ceil.2 h_depth)).trans (hf g₀ hg₀ α))

open IsLocalRing Function Module Finset Fintype Ideal

variable {O : Type} {n : ℕ} [CommRing O] [IsDomain O] [CharZero O]
variable (T : FrobeniusCycle N W O) {a r : Fin k}

/-- A defect of at least 2(q+1)j/(q−1) buys j additional powers of the distinguished square root. -/
theorem edge_divisibility {m j : ℕ} (i : ZMod N) (ha : a < r) {F : Exponents N k n → O}
    (hF : ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β)
    {β : Exponents N k n} {g : GL (Fin k) W}
    (hβ : defectPerPower T * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ (m + j) ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β := by
  -- The depth rises by `1` along the root `(a, r)` in each letter.
  have h_depth (δ : Exponents N k n) : (exponentOf δ).weight (fun x : Fin k × ZMod N ↦
      (T.deepIndicator r x : ℝ)) = T.depth k n r δ := by simp [depth, Finsupp.weight_eq_sum]
  have h_step (s : ZMod N) :
      (T.deepIndicator r (T.rootVar a r s) : ℝ) - T.deepIndicator r (T.rootVar r a s) = 1 := by
    by_cases h_even : T.isEven s <;> simp [deepIndicator, rootVar, h_even, ha]
  have h_translates (γ : GL (Fin k) W) (_ : γ ∈ rootSL W a r) :
      T.polyAction γ (polyOfCoeffs (T.letterRep n g *ᵥ F)) ∈
        gaussFiltration (adicFiltration T.sqrtPrime)
          (fun x : Fin k × ZMod N ↦ (T.deepIndicator r x : ℝ)) m := by
    rw [polyAction_polyOfCoeffs, mulVec_mulVec, ← map_mul, polyOfCoeffs, LinearMap.sum_apply]
    refine _root_.sum_mem fun δ _ ↦ monomial_mem_gaussFiltration ?_
    change T.sqrtPrime ^ ⌈m - (exponentOf δ).weight fun x ↦ (T.deepIndicator r x : ℝ)⌉₊ ∣ _
    rw [h_depth, Nat.ceil_sub_natCast, Nat.ceil_natCast]
    exact pow_sub_dvd_of_pow_dvd_pow_mul T.sqrtPrime_ne_zero (hF (γ * g) δ)
  -- Lower the depth by the fraction of the defect available for this cycle.
  set defect : ℝ := (exponentOf β).weight (T.defectWeight i a r) with h_defect
  have h_gain : T.sqrtPrime ^ ⌈m - (T.depth k n r β - defect / defectPerPower T)⌉₊ ∣ (T.letterRep n g *ᵥ F) β := by
    simpa [h_defect, weight_sub_scaled, h_depth, polyOfCoeffs, coeff_sum] using
      mem_tilted_filtration T i h_step h_translates (exponentOf β)
  have h_exponent : m + j ≤ T.depth k n r β + ⌈m - (T.depth k n r β - defect / defectPerPower T)⌉₊ := by
    have hscale : (j : ℝ) ≤ defect / defectPerPower T :=
      (le_div_iff₀ (defectPerPower_pos T)).mpr (by simpa only [mul_comm] using hβ)
    rify
    linarith [Nat.le_ceil (m - (T.depth k n r β - defect / defectPerPower T))]
  exact (pow_dvd_pow T.sqrtPrime h_exponent).trans
    (by simpa only [pow_add] using mul_dvd_mul_left _ h_gain)

/-- Thirteen units of defect suffice for six additional powers in every admissible cycle. -/
theorem uniform_divisibility {m j : ℕ} (i : ZMod N) (ha : a < r) {F : Exponents N k n → O}
    (hF : ∀ (g : GL (Fin k) W) (β : Exponents N k n),
      T.sqrtPrime ^ m ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β)
    {β : Exponents N k n} {g : GL (Fin k) W}
    (hβ : (13 / 6 : ℝ) * j ≤ (exponentOf β).weight (T.defectWeight i a r)) :
    T.sqrtPrime ^ (m + j) ∣ T.sqrtPrime ^ T.depth k n r β * (T.letterRep n g *ᵥ F) β :=
  edge_divisibility T i ha hF
    ((mul_le_mul_of_nonneg_right (defectPerPower_le T) (Nat.cast_nonneg j)).trans hβ)

end HearthlineRootExample
