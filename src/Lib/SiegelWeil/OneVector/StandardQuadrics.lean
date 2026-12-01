module

public import Lib.DiscreteSeries.Bruhat.QuadricBlocks
public import Lib.SiegelWeil.OneVector.FinitePlaceDensity

/-!
# The quadrics of the standard form at a finite place

At a finite place the standard hermitian form of rank at least two has a basis that begins with a
hyperbolic pair, and an integral basis of hyperbolic pairs followed by orthonormal vectors. So the
volume disintegrates along the form, and on a quadric the mass of a box is bounded by the integral
of the content index over the box.

* `New.Floors.IntegralPlace.isDisintegration_of_hyperbolic_basis`: the disintegration.
* `New.Floors.IntegralPlace.quadricMeasure_coordinateBox_le`: the mass of a box on a quadric of
  hyperbolic planes plus a form.
* `New.Floors.IntegralPlace.exists_kernel_isDisintegration_le`: if ζ_R(μ) ≤ 2 and the rank is at
  least 2μ + 4, then some s-finite kernel is a disintegration of the volume for which the points y
  of a quadric with u y integral, for a unit u, have bounded mass.

Notions from other files:
* `New.Floors.Place.IsDisintegration`: a family of measures on the quadrics of a form, continuous
  in the index, whose integral over the index is a given measure.
* `New.Floors.Place.quadricMeasure`: the measure on a quadric of a hyperbolic plane plus a form.
* `New.idealZeta`: the sum ζ_R(s) of [R : I]^(−s) over the ideals I of finite index in R.
* `New.Floors.IntegralPlace.contentIndex`: the volume of the set of c with c p integral, for a
  vector p with a unit entry.
* `New.Floors.coordinateBox`: the vectors with all coordinates in a given set.

## Relation to the literature

Known result: a local density bound for hermitian forms. See
`Lib.SiegelWeil.OneVector.SiegelClassSum`.
-/

@[expose] public section

noncomputable section

namespace New.Floors

open Matrix MeasureTheory Measure ProbabilityTheory ENNReal Fintype FloorGroups Place SemilocalField
  Function

section Place

variable {A ι κ : Type} [CommRing A] [StarRing A] [TopologicalSpace A] [MeasureSpace A]
  [P : Place A] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Let `B` have as many columns as rows, with Gram matrix `planeSumGram S` for the form `T`: a
hyperbolic plane plus `S`. Let `det T` have modulus one (a matrix scales the volume by the modulus
of its determinant) and let `S` be hermitian with `S * S = 1`, so that the columns of `B` are a
basis. Then `B` carries the measures `P.quadricMeasure S b`, on the quadrics of norm `δ⁻¹ b` for
`planeSumGram S` (`δ = P.skewUnit`), to a disintegration of the volume along `T`: they are the fiber
measures of the volume on the quadrics `x* T x = δ⁻¹ b`. -/
lemma Place.isDisintegration_map_quadricMeasure {T : Matrix ι ι A}
    {S : Matrix κ κ A} {B : Matrix ι (Fin 2 ⊕ κ) A} (h_gram : Bᴴ * T * B = planeSumGram S)
    (h_card : card ι = card (Fin 2 ⊕ κ)) (hT : P.modulus T.det = 1) (hS : Sᴴ = S)
    (hS_sq : S * S = 1) :
    P.IsDisintegration volume T
      fun b : skewAdjoint A ↦ (P.quadricMeasure S b).map (B *ᵥ ·) := by
  have h_plane : planeSumGram S * planeSumGram S = 1 := by
    simp [fromBlocks_multiply, hS_sq, ← one_fin_two]
  have h_vol : MeasurePreserving (B *ᵥ ·) :=
    P.measurePreserving_mulVec_of_gram_sq h_card hT (by rw [h_gram, sq, h_plane])
  have h_left : planeSumGram S * (Bᴴ * T) * B = 1 := by
    rw [Matrix.mul_assoc, h_gram, h_plane]
  rw [← h_vol.map_eq]
  exact (isDisintegration_quadricMeasure hS).map h_gram h_left

omit [DecidableEq ι] in
/-- The mass of a measurable set `S` on the quadric of `b` is the integral, over the parameters `p`
of the chart, of the mass of `S` in the fibre of the chart over `p`. -/
lemma Place.quadricMeasure_apply (T : Matrix ι ι A) (b : skewAdjoint A) {S : Set (Fin 2 ⊕ ι → A)}
    (hS : MeasurableSet S) :
    P.quadricMeasure T b S = ∫⁻ p, ∫⁻ a, S.indicator 1 (flatChart T b (p, a)) ∂P.skewMeasure := by
  have h_ind : Measurable (S.indicator (1 : (Fin 2 ⊕ ι → A) → ℝ≥0∞)) :=
    measurable_one.indicator hS
  have h_chart : Measurable fun z : (A × (ι → A)) × skewAdjoint A ↦ flatChart T b z :=
    ((measurable_flatChart (T := T)).comp measurable_prodMk_left :)
  rw [← lintegral_indicator_one hS, quadricMeasure, lintegral_map h_ind h_chart,
    lintegral_prod (fun z ↦ S.indicator 1 (flatChart T b z)) (h_ind.comp h_chart).aemeasurable]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Let `g` be a measurable function of the parameters `(t, w)` of a chart, with `w` indexed by
`ι ⊕ κ`. Then the integral of `g` is the iterated integral over `t`, then over the last block `w'`
of `w`, and innermost over its first block `w₁`. -/
lemma lintegral_prod_sumElim {g : A × (ι ⊕ κ → A) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p = ∫⁻ t : A, ∫⁻ w' : κ → A, ∫⁻ w₁ : ι → A, g (t, w₁ ⊕ᵥ w') := by
  rw [volume_eq_prod, lintegral_prod _ hg.aemeasurable]
  refine lintegral_congr fun t ↦ ?_
  have hg_t : Measurable fun y : ι ⊕ κ → A ↦ g (t, y) := by fun_prop
  rw [← (measurePreserving_sumElim (A := A) (ι := ι) (κ := κ)).lintegral_comp hg_t,
    volume_eq_prod, lintegral_prod_symm' (fun a : (ι → A) × (κ → A) ↦ g (t, a.1 ⊕ᵥ a.2))
      (hg_t.comp measurable_sumElim_pair)]

omit [DecidableEq ι] in
/-- Let `f` be a measurable function on `Fin 2 ⊕ ι → A`. Then the integral of `f` is the integral,
over the parameters `(t, w)`, of the integral of `f (![s, t] ⊕ᵥ w)` over `s`. -/
lemma lintegral_lintegral_pair_sumElim {f : (Fin 2 ⊕ ι → A) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p : A × (ι → A), ∫⁻ s : A, f (![s, p.1] ⊕ᵥ p.2) = ∫⁻ x, f x :=
  calc ∫⁻ p : A × (ι → A), ∫⁻ s : A, f (![s, p.1] ⊕ᵥ p.2)
      = ∫⁻ r : A × A × (ι → A), f (![r.1, r.2.1] ⊕ᵥ r.2.2) :=
        (lintegral_prod_symm' _ (hf.comp measurePreserving_pair_sumElim.measurable)).symm
    _ = ∫⁻ x, f x := measurePreserving_pair_sumElim.lintegral_comp hf

end Place

/-! ### The mass of a box on a quadric of hyperbolic planes -/

section Form

variable {A σ ν : Type} [CommRing A] [StarRing A] [Fintype σ] [DecidableEq σ] [Fintype ν]

/-- The value of the form of `σ` hyperbolic planes plus `T` at a vector with first block `w₁`. -/
lemma star_dotProduct_hyperbolicGram_mulVec (T : Matrix ν ν A) (w₁ : σ → A) (w' : ν ⊕ σ → A) :
    star (w₁ ⊕ᵥ w') ⬝ᵥ hyperbolicGram σ T *ᵥ (w₁ ⊕ᵥ w') =
      star w₁ ⬝ᵥ (fun j ↦ w' (.inr j)) + star (fun j ↦ w' (.inr j)) ⬝ᵥ w₁ +
        star (fun k ↦ w' (.inl k)) ⬝ᵥ T *ᵥ (fun k ↦ w' (.inl k)) := by
  simp [hyperbolicGram, dotProduct, mulVec, Fintype.sum_sum_type, Matrix.one_apply, mul_add,
    Finset.sum_add_distrib]
  ring

end Form

namespace IntegralPlace

open Sum Set

variable {A : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A]
  {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]

/-- The box of the vectors `y` with `u y` integral is measurable. -/
lemma measurableSet_coordinateBox (κ : Type) [Finite κ] (u : Aˣ) :
    MeasurableSet (coordinateBox κ {x : A | u.val * x ∈ P.integers}) := by
  have h_eq : coordinateBox κ {x : A | u.val * x ∈ P.integers} =
      ⋂ i, (fun v : κ → A ↦ u.val * v i) ⁻¹' (P.integers : Set A) := by
    ext v
    simp
  rw [h_eq]
  exact .iInter fun i ↦ isCompact_O.measurableSet.preimage (by fun_prop)

/-- Let `ζ_R(μ) ≤ 2` and let `σ` have at least `μ + 1` elements. Over the box of the `x` with `u x`
integral, `u` a unit, the integral of the content index of the last block of `x` is at most
`ζ_R(μ) |u|^(-d)`, where `d + 1` is the number of coordinates. -/
lemma setLIntegral_coordinateBox_contentIndex_le {μ : ℕ} (hμ : idealZeta P.integers μ ≤ 2)
    (hσ : μ + 1 ≤ card σ) (i₀ : σ) (u : Aˣ) :
    ∫⁻ x in coordinateBox (Fin 2 ⊕ σ ⊕ ν ⊕ σ) {x : A | u.val * x ∈ P.integers},
        contentIndex i₀ (fun j : σ ↦ x (inr (inr (inr j)))) ≤
      idealZeta P.integers μ * (P.modulus u)⁻¹ ^ (2 * card σ + card ν + 1) := by
  let eσ : (Fin 2 ⊕ σ ⊕ ν) ⊕ σ ≃ Fin 2 ⊕ σ ⊕ ν ⊕ σ :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumAssoc _ _ _))
  have h_card : card (Fin 2 ⊕ σ ⊕ ν) + (card σ - 1) = 2 * card σ + card ν + 1 := by
    simp only [card_sum, card_fin]
    lia
  have h_le := lintegral_contentIndex_pow_le (P := P) (s := 1) hμ (k := card σ - 1) eσ i₀
    (V := 1) u (one_mem _) ⟨h_card, by lia, by lia⟩
  simpa [eσ, coordinateBox, Fin.forall_fin_two] using h_le

/-- The displacement of the first hyperbolic block for a skew change `x`,
using a row `r` representing the content `c` of the paired block. -/
private def quadricShift (c : Aˣ) (r : σ → A) (x : skewAdjoint A) : σ → A :=
  star (P.element * P.skewUnit⁻¹.val * x.val * c⁻¹.val) • star r

omit [DecidableEq σ] in
/-- Pairing `quadricShift c r x` with a vector `v` satisfying `r ⬝ᵥ v = c` produces the hermitian
contribution `δ⁻¹ x` (`δ = P.skewUnit`). -/
private lemma quadricShift_hermitian_pair (c : Aˣ) (v r : σ → A) (hrv : r ⬝ᵥ v = c.val)
    (x : skewAdjoint A) :
    star (quadricShift c r x) ⬝ᵥ v + star v ⬝ᵥ quadricShift c r x =
      P.skewUnit⁻¹.val * x.val := by
  let y : A := P.element * P.skewUnit⁻¹.val * x.val * c⁻¹.val
  have h_star : star (quadricShift c r x) = y • r := by
    ext j
    simp [quadricShift, y]
  have hx : star x.val = -x.val := skewAdjoint.star_val_eq
  have hy : y * c = P.element * P.skewUnit⁻¹.val * x.val := by
    simp only [y]
    linear_combination (P.element * P.skewUnit⁻¹.val * x.val) * c.inv_mul
  have h_conj : star v ⬝ᵥ quadricShift c r x = star (y * c) := by
    rw [quadricShift, dotProduct_smul, star_dotProduct_star, hrv, smul_eq_mul]
    exact (star_mul' _ _).symm
  rw [h_star, smul_dotProduct, hrv, smul_eq_mul, h_conj, hy, star_mul, star_mul,
    P.star_skewUnit_inv, hx]
  linear_combination (P.skewUnit⁻¹.val * x.val) * P.element_add_star

omit [DecidableEq σ] in
/-- Let `r` be an integral vector with `r ⬝ᵥ v = c` for a unit `c`, and let `x` be skew with
`(c c̄)⁻¹ x` integral. Then some `e` with `c⁻¹ e` integral satisfies
`star e ⬝ᵥ v + star v ⬝ᵥ e = δ⁻¹ x`, where `δ = P.skewUnit`. -/
lemma exists_star_dotProduct_add_eq {v r : σ → A} (hr : r ∈ intVectors P.integers σ) {c : Aˣ}
    (hrv : r ⬝ᵥ v = c) {x : skewAdjoint A} (hx : ((c * star c)⁻¹ : Aˣ).val * x.val ∈ P.integers) :
    ∃ e : σ → A, (∀ j, c⁻¹.val * e j ∈ P.integers) ∧
      star e ⬝ᵥ v + star v ⬝ᵥ e = P.skewUnit⁻¹.val * x.val := by
  -- Take `e = star y • star r` with `y = τ δ⁻¹ x c⁻¹`.
  let y : A := P.element * P.skewUnit⁻¹.val * x.val * c⁻¹.val
  refine ⟨quadricShift c r x, fun j ↦ ?_, ?_⟩
  · -- With `x = c c̄ ρ` for an integral `ρ`, the entries of `c⁻¹ e` are `τ̄ δ̄⁻¹ ρ̄ r̄_j`.
    let ρ : A := ((c * star c)⁻¹ : Aˣ).val * x.val
    have hρ : ρ ∈ P.integers := hx
    have hx_eq : x.val = ((c * star c : Aˣ) : A) * ρ :=
      (Units.mul_inv_cancel_left (c * star c) x.val).symm
    have hy : y = P.element * P.skewUnit⁻¹.val * star c.val * ρ := by
      simp only [y, hx_eq, Units.val_mul, Units.coe_star]
      linear_combination (P.element * P.skewUnit⁻¹.val * star c.val * ρ) * c.mul_inv
    change c⁻¹.val * (star y • star r) j ∈ P.integers
    have h_eq : c⁻¹.val * (star y • star r) j =
        star P.element * star P.skewUnit⁻¹.val * star ρ * star (r j) := by
      simp only [Pi.smul_apply, Pi.star_apply, smul_eq_mul, hy, star_mul, star_star]
      linear_combination (star P.element * star P.skewUnit⁻¹.val * star ρ * star (r j)) * c.inv_mul
    have h_star {z : A} (hz : z ∈ P.integers) : star z ∈ P.integers :=
      P.isAdelic.toIsStarStable.star_mem hz
    rw [h_eq]
    exact mul_mem (mul_mem (mul_mem (h_star P.element_mem) (h_star P.skewUnit_inv_mem))
      (h_star hρ)) (h_star (hr j))
  · exact quadricShift_hermitian_pair c v r hrv x

omit [DecidableEq ν] in
/-- Suppose `a v` is integral exactly when `c a` is, for the last block `v` of `w'`.
Let `c⁻¹ e` be integral with `star e ⬝ᵥ v + star v ⬝ᵥ e = δ⁻¹ x`. Then moving the first block along
`e` carries the chart points over the quadric of `b` to those over the quadric of `b + x`, and keeps
the box of the `y` with `u y` integral. -/
lemma flatChart_mem_coordinateBox_iff_add (T : Matrix ν ν A) {w' : ν ⊕ σ → A} {c : Aˣ}
    (hc : ∀ a : A, (∀ j : σ, a * w' (inr j) ∈ P.integers) ↔ c.val * a ∈ P.integers) {e : σ → A}
    (he_int : ∀ j, c⁻¹.val * e j ∈ P.integers) {x : skewAdjoint A}
    (he : star e ⬝ᵥ (fun j ↦ w' (inr j)) + star (fun j ↦ w' (inr j)) ⬝ᵥ e =
      P.skewUnit⁻¹.val * x.val)
    (b : skewAdjoint A) (u : Aˣ) (t : A) (w₁ : σ → A) (a : skewAdjoint A) :
    flatChart (hyperbolicGram σ T) b ((t, w₁ ⊕ᵥ w'), a) ∈
        coordinateBox _ {z : A | u.val * z ∈ P.integers} ↔
      flatChart (hyperbolicGram σ T) (b + x) ((t, (w₁ + e) ⊕ᵥ w'), a) ∈
        coordinateBox _ {z : A | u.val * z ∈ P.integers} := by
  -- The value of the form moves by `δ⁻¹ x`, so the first coordinate of the chart point is kept.
  have h_value : P.skewUnit⁻¹.val * (b + x : skewAdjoint A).val -
        star ((w₁ + e) ⊕ᵥ w') ⬝ᵥ hyperbolicGram σ T *ᵥ ((w₁ + e) ⊕ᵥ w') =
      P.skewUnit⁻¹.val * b.val - star (w₁ ⊕ᵥ w') ⬝ᵥ hyperbolicGram σ T *ᵥ (w₁ ⊕ᵥ w') := by
    rw [star_dotProduct_hyperbolicGram_mulVec, star_dotProduct_hyperbolicGram_mulVec,
      star_add, add_dotProduct, dotProduct_add, AddSubgroup.coe_add]
    linear_combination -he
  have h_mem (s : A) (w₁ : σ → A) :
      (![s, t] ⊕ᵥ (w₁ ⊕ᵥ w')) ∈ coordinateBox (Fin 2 ⊕ σ ⊕ ν ⊕ σ) {z : A | u.val * z ∈ P.integers} ↔
        (u.val * s ∈ P.integers ∧ u.val * t ∈ P.integers) ∧ (∀ j, u.val * w₁ j ∈ P.integers) ∧
          ∀ k, u.val * w' k ∈ P.integers := by
    simp [Fin.forall_fin_two]
  simp only [flatChart, h_value]
  rw [h_mem, h_mem]
  refine and_congr_right fun _ ↦ and_congr_left fun hw' ↦ ?_
  -- `(hc u).1` takes `hw' (inr j)` on the paired block and gives `c * u ∈ P.integers`.
  have hcu : c.val * u.val ∈ P.integers := (hc u).1 fun j ↦ hw' (inr j)
  have hu_e (j : σ) : u.val * e j ∈ P.integers := by
    have h_eq : u.val * e j = c.val * u.val * (c⁻¹.val * e j) := by
      linear_combination (-(u.val * e j)) * c.mul_inv
    rw [h_eq]
    exact mul_mem hcu (he_int j)
  exact forall_congr' fun j ↦ by
    simp [mul_add, add_mem_cancel_right (hu_e j)]

omit [DecidableEq ν] in
/-- Let `t ∈ A` and let the last block `v` of `w'` have a unit entry. On the chart of the quadrics
of the hyperbolic planes indexed by `σ` plus `T`, the mass of the box of the `y` with `u y`
integral in the fibres over the parameters `(t, w₁ ⊕ᵥ w')` on the quadric of `b`, integrated over
`w₁`, is at most the content index of `v` times the same integral over all quadrics. -/
lemma lintegral_flatChart_coordinateBox_le_contentIndex_mul (T : Matrix ν ν A)
    (b : skewAdjoint A) (u : Aˣ) (t : A) {w' : ν ⊕ σ → A} {i₀ : σ}
    (hw' : IsUnit (w' (inr i₀))) :
    ∫⁻ w₁ : σ → A, ∫⁻ a, (coordinateBox _ {x : A | u.val * x ∈ P.integers}).indicator 1
        (flatChart (hyperbolicGram σ T) b ((t, w₁ ⊕ᵥ w'), a)) ∂P.skewMeasure ≤
      contentIndex i₀ (fun j ↦ w' (inr j)) *
        ∫⁻ w₁ : σ → A, ∫⁻ β, ∫⁻ a, (coordinateBox _ {x : A | u.val * x ∈ P.integers}).indicator 1
          (flatChart (hyperbolicGram σ T) β ((t, w₁ ⊕ᵥ w'), a)) ∂P.skewMeasure ∂P.skewMeasure := by
  classical
  let S : Set (Fin 2 ⊕ σ ⊕ ν ⊕ σ → A) := coordinateBox _ {x : A | u.val * x ∈ P.integers}
  have h_ind : Measurable (S.indicator (1 : (Fin 2 ⊕ σ ⊕ ν ⊕ σ → A) → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_coordinateBox _ u)
  -- The mass of the box in the fibre of the chart over `(t, w₁ ⊕ᵥ w')`, on the quadric of `β`.
  let F (β : skewAdjoint A) (w₁ : σ → A) : ℝ≥0∞ :=
    ∫⁻ a, S.indicator 1 (flatChart (hyperbolicGram σ T) β ((t, w₁ ⊕ᵥ w'), a)) ∂P.skewMeasure
  -- The content construction supplies both the integral row representing `c` and its
  -- multiplier equivalence `hc` for the paired block of `w'`.
  obtain ⟨c, r, hr, hrv, hc⟩ := exists_content (p := fun j ↦ w' (inr j)) hw'
  have hW_eq : contentIndex i₀ (fun j ↦ w' (inr j)) = (P.modulus c)⁻¹ := by
    have h_set : {a : A | ∀ j : σ, a * w' (inr j) ∈ P.integers} = {a | c.val * a ∈ P.integers} :=
      Set.ext hc
    simp only [contentIndex, iInf_pos hw', h_set, volume_setOf_mul_mem]
  have h_ne_zero : P.modulus c ≠ 0 := by simp
  have h_ne_top : P.modulus c ≠ ∞ := by simp
  -- The skew elements by which the quadric may be moved.
  let K : Set (skewAdjoint A) := {x | ((c * star c)⁻¹ : Aˣ).val * x.val ∈ P.integers}
  have hK_meas : MeasurableSet K := isCompact_O.measurableSet.preimage (by fun_prop)
  have hK : P.skewMeasure K = P.modulus c := by
    have h_star : star ((c * star c)⁻¹ : Aˣ).val = ((c * star c)⁻¹ : Aˣ) := by
      rw [← Units.coe_star, star_inv, star_mul, star_star]
    rw [skewMeasure_setOf_mul_mem _ h_star]
    simp [modulus_inv, ← sq, ← rpow_natCast_mul]
  -- Moving the first block along some `e` moves the quadric of `b` to that of `b + x`.
  have h_shift : ∀ x ∈ K, ∫⁻ w₁, F b w₁ = ∫⁻ w₁, F (b + x) w₁ := fun x hx ↦ by
    obtain ⟨e, he_int, he⟩ := exists_star_dotProduct_add_eq hr hrv hx
    calc ∫⁻ w₁, F b w₁ = ∫⁻ w₁, F (b + x) (w₁ + e) := by
          refine lintegral_congr fun w₁ ↦ lintegral_congr fun a ↦ ?_
          rw [indicator_apply, indicator_apply]
          exact if_congr (flatChart_mem_coordinateBox_iff_add T hc he_int he b u t w₁ a) rfl rfl
      _ = _ := lintegral_add_right_eq_self (F (b + x)) e
  have h_elim : Measurable fun w₁ : σ → A ↦ (w₁ ⊕ᵥ w' : σ ⊕ ν ⊕ σ → A) :=
    measurable_sumElim_pair.comp (measurable_id.prodMk measurable_const)
  have hF : Measurable (uncurry F) :=
    (h_ind.comp (measurable_flatChart.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_const.prodMk (h_elim.comp (measurable_snd.comp measurable_fst))).prodMk
        measurable_snd)))).lintegral_prod_right'
  have h_swap : AEMeasurable (uncurry fun (x : skewAdjoint A) (w₁ : σ → A) ↦ F (b + x) w₁)
      (P.skewMeasure.prod volume) :=
    (hF.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)).aemeasurable
  -- Average over the moves `x ∈ K`, a set of measure `|c|`.
  rw [hW_eq]
  calc ∫⁻ w₁, F b w₁
      = (P.modulus c)⁻¹ * ((∫⁻ w₁, F b w₁) * P.skewMeasure K) := by
        rw [hK, mul_left_comm, ENNReal.inv_mul_cancel h_ne_zero h_ne_top, mul_one]
    _ = (P.modulus c)⁻¹ * ∫⁻ x in K, (∫⁻ w₁, F (b + x) w₁) ∂P.skewMeasure := by
        rw [← setLIntegral_const, setLIntegral_congr_fun hK_meas h_shift]
    _ ≤ (P.modulus c)⁻¹ * ∫⁻ x, (∫⁻ w₁, F (b + x) w₁) ∂P.skewMeasure := by
        gcongr
        exact Measure.restrict_le_self
    _ = (P.modulus c)⁻¹ * ∫⁻ w₁, ∫⁻ x, F (b + x) w₁ ∂P.skewMeasure := by
        rw [lintegral_lintegral_swap h_swap]
    _ = (P.modulus c)⁻¹ * ∫⁻ w₁, ∫⁻ β, F β w₁ ∂P.skewMeasure := by
        congr 2 with w₁
        exact lintegral_add_left_eq_self (fun β ↦ F β w₁) b

/-- Let `ζ_R(μ) ≤ 2` and let `σ` have at least `μ + 1` elements. On the quadric of any skew `b`
for one hyperbolic plane, the hyperbolic planes indexed by `σ` and a hermitian form `T`, the points
`y` with `u y` integral, `u` a unit, have mass at most `ζ_R(μ) |u|^(-d)`, where `d + 1` is the
rank.

Fix the half `v` of the hyperbolic coordinates indexed by `σ` that is paired with the first block
`w₁`. The form is linear in `w₁`, so moving `w₁` along an integral vector `r` with `r · v = c`, the
content of `v`, moves the quadric of `b` to that of `b + x`, for `x` in a set of skew elements of
measure `|c|`, and keeps the box. So the mass on one quadric is at most `|c|⁻¹`, the content index
of `v`, times the mass on all quadrics, which is the volume
(`lintegral_form_eq_lintegral_flatChart`), and `lintegral_contentIndex_pow_le` bounds the integral
of the content index over the box. -/
theorem quadricMeasure_coordinateBox_le {μ : ℕ} (hμ : idealZeta P.integers μ ≤ 2)
    (hσ : μ + 1 ≤ card σ) {T : Matrix ν ν A} (hT : Tᴴ = T) (b : skewAdjoint A) (u : Aˣ) :
    P.quadricMeasure (hyperbolicGram σ T) b
        (coordinateBox (Fin 2 ⊕ σ ⊕ ν ⊕ σ) {x : A | u.val * x ∈ P.integers}) ≤
      idealZeta P.integers μ * (P.modulus u)⁻¹ ^ (2 * card σ + card ν + 1) := by
  classical
  obtain ⟨i₀⟩ : Nonempty σ := card_pos_iff.1 (by lia)
  have hH : (hyperbolicGram σ T)ᴴ = hyperbolicGram σ T := by
    rw [conjTranspose_hyperbolicGram, hT]
  set H : Matrix (σ ⊕ ν ⊕ σ) (σ ⊕ ν ⊕ σ) A := hyperbolicGram σ T
  let S : Set (Fin 2 ⊕ σ ⊕ ν ⊕ σ → A) := coordinateBox _ {x : A | u.val * x ∈ P.integers}
  have hS : MeasurableSet S := measurableSet_coordinateBox _ u
  let ind : (Fin 2 ⊕ σ ⊕ ν ⊕ σ → A) → ℝ≥0∞ := S.indicator 1
  have h_ind : Measurable ind := measurable_one.indicator hS
  -- The mass of the box in the fibre of the chart over `p`, on the quadric of `β`.
  let F (β : skewAdjoint A) (p : A × (σ ⊕ ν ⊕ σ → A)) : ℝ≥0∞ :=
    ∫⁻ a, ind (flatChart H β (p, a)) ∂P.skewMeasure
  have h_chart : Measurable fun z : (A × (σ ⊕ ν ⊕ σ → A)) × skewAdjoint A ↦ flatChart H b z :=
    ((measurable_flatChart (T := H)).comp measurable_prodMk_left :)
  have hF : Measurable (F b) := (h_ind.comp h_chart).lintegral_prod_right'
  -- The box, weighted by the content index of the last block.
  let W (w' : ν ⊕ σ → A) : ℝ≥0∞ := contentIndex i₀ fun j : σ ↦ w' (inr j)
  let Φ (x : Fin 2 ⊕ σ ⊕ ν ⊕ σ → A) : ℝ≥0∞ := ind x * W fun k ↦ x (inr (inr k))
  have hΦ : Measurable Φ := h_ind.mul ((by fun_prop : Measurable W).comp (by fun_prop :
    Measurable fun x : Fin 2 ⊕ σ ⊕ ν ⊕ σ → A ↦ fun k : ν ⊕ σ ↦ x (inr (inr k))))
  let M (p : A × (σ ⊕ ν ⊕ σ → A)) : ℝ≥0∞ := ∫⁻ s : A, Φ (![s, p.1] ⊕ᵥ p.2)
  have hM : Measurable M := (hΦ.comp measurePreserving_pair_sumElim.measurable).lintegral_prod_left'
  calc P.quadricMeasure H b S
      = ∫⁻ t : A, ∫⁻ w' : ν ⊕ σ → A, ∫⁻ w₁ : σ → A, F b (t, w₁ ⊕ᵥ w') :=
        (quadricMeasure_apply H b hS).trans (lintegral_prod_sumElim hF)
    _ ≤ ∫⁻ t : A, ∫⁻ w' : ν ⊕ σ → A, ∫⁻ w₁ : σ → A, M (t, w₁ ⊕ᵥ w') := by
        refine lintegral_le_of_ae_imp P.ae_isUnit fun t' ht ↦ ?_
        obtain ⟨t, rfl⟩ := ht
        refine lintegral_le_of_ae_imp ((tendsto_eval_ae_ae (i := inr i₀)).eventually P.ae_isUnit)
          fun w' (hw' : IsUnit (w' (inr i₀))) ↦ ?_
        -- The mass on one quadric is at most the content index of the last block of `w'` times the
        -- mass on all quadrics, which is the integral over `s`.
        calc ∫⁻ w₁, F b (↑t, w₁ ⊕ᵥ w')
            ≤ W w' * ∫⁻ w₁, ∫⁻ β, F β (↑t, w₁ ⊕ᵥ w') ∂P.skewMeasure :=
              lintegral_flatChart_coordinateBox_le_contentIndex_mul T b u t hw'
          _ = W w' * ∫⁻ w₁, ∫⁻ s, ind (![s, ↑t] ⊕ᵥ (w₁ ⊕ᵥ w')) := by
              congr 2 with w₁
              exact (lintegral_form_eq_lintegral_flatChart hH (f := fun q ↦ ind q.2)
                (h_ind.comp measurable_snd) t (w₁ ⊕ᵥ w')).symm
          _ ≤ ∫⁻ w₁, ∫⁻ s, W w' * ind (![s, ↑t] ⊕ᵥ (w₁ ⊕ᵥ w')) :=
              (lintegral_const_mul_le _ _).trans (lintegral_mono fun _ ↦ lintegral_const_mul_le _ _)
          _ = ∫⁻ w₁, M (↑t, w₁ ⊕ᵥ w') :=
              lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ mul_comm _ _
    _ = ∫⁻ x in S, contentIndex i₀ fun j ↦ x (inr (inr (inr j))) := by
        rw [← lintegral_prod_sumElim hM]
        refine (lintegral_lintegral_pair_sumElim hΦ).trans ?_
        rw [← lintegral_indicator hS]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ S <;> simp [Φ, ind, W, hx]
    _ ≤ _ := setLIntegral_coordinateBox_contentIndex_le hμ hσ i₀ u

end IntegralPlace

/-! ### The standard form -/

variable {A κ : Type} [SemilocalField A] [StarRing A] [P : IntegralPlace A] [Fintype κ]

/-- A finite type with at least two elements has the cardinality of a pair plus a rest. -/
lemma card_eq_card_pair_sum (h : 2 ≤ card κ) : card κ = card (Fin 2 ⊕ Fin (card κ - 2)) := by
  rw [card_sum, card_fin, card_fin, Nat.add_sub_cancel' h]

/-- An orthonormal block splits integrally into hyperbolic pairs indexed by `σ` and
orthonormal vectors indexed by `ν`. -/
lemma IntegralPlace.exists_integral_hyperbolicBlock (σ ν : Type) [Fintype σ] [DecidableEq σ]
    [Fintype ν] [DecidableEq ν] :
    ∃ C : Matrix (σ ⊕ ν ⊕ σ) (σ ⊕ ν ⊕ σ) A,
      Cᴴ * C = hyperbolicGram σ 1 ∧ IsIntMatrix P.integers C := by
  obtain ⟨c, hc_mem, hc⟩ := P.isAdelic.exists_norm_neg_one
  have hτ := P.element_add_star
  -- For each index in `σ`, replace the orthonormal vectors `x`, `y` by
  -- `x + c y`, `τ̄ x - τ c y`, where `τ = P.element` has trace one.
  let C' : Matrix (σ ⊕ ν ⊕ σ) (σ ⊕ ν ⊕ σ) A :=
    fromBlocks 1 (fromCols 0 (star P.element • 1)) (fromRows 0 (c • 1))
      (fromBlocks 1 0 0 (-(P.element * c) • 1))
  have hC' : C'ᴴ * C' = hyperbolicGram σ 1 := by
    ext (i | i | i) (j | j | j) <;>
      simp [C', hyperbolicGram, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    all_goals obtain rfl | hij := eq_or_ne j i <;> simp_all <;> grind
  refine ⟨C', hC', ?_⟩
  rintro (i | i | i) (j | j | j) <;>
    simp [C', Matrix.one_apply, ite_mem, mul_mem, hc_mem, P.element_mem,
      IsStarStable.star_mem]

/-- At a finite place, the standard hermitian form has an integral basis that consists of one
hyperbolic pair, the hyperbolic pairs indexed by `σ`, and orthonormal vectors indexed by `ν`: its
Gram matrix is `planeSumGram (hyperbolicGram σ 1)`. -/
lemma IntegralPlace.exists_split_basis {σ ν : Type} [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] (h : card κ = card (Fin 2 ⊕ σ ⊕ ν ⊕ σ)) :
    ∃ B : Matrix κ (Fin 2 ⊕ σ ⊕ ν ⊕ σ) A,
      Bᴴ * B = planeSumGram (hyperbolicGram σ (1 : Matrix ν ν A)) ∧ IsIntMatrix P.integers B := by
  -- Give the first hyperbolic pair the extra index `none`.
  obtain ⟨C, hC, h_int⟩ := P.exists_integral_hyperbolicBlock (Option σ) ν
  let row : κ ≃ Option σ ⊕ ν ⊕ Option σ := equivOfCardEq (by simp_all +arith)
  let col : Fin 2 ⊕ σ ⊕ ν ⊕ σ → Option σ ⊕ ν ⊕ Option σ
    | .inl i => if i = 0 then .inl none else .inr (.inr none)
    | .inr (.inl i) => .inl (some i)
    | .inr (.inr (.inl i)) => .inr (.inl i)
    | .inr (.inr (.inr i)) => .inr (.inr (some i))
  refine ⟨C.submatrix row col, ?_, fun i j ↦ h_int (row i) (col j)⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hC]
  ext (i | i | i | i) (j | j | j | j)
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals simp [col, planeSumGram, hyperbolicGram, Matrix.one_apply]

/-- At a finite place, the standard hermitian form of rank at least two has a basis that begins
with a hyperbolic pair and ends with orthonormal vectors: its Gram matrix is `planeSumGram 1`. -/
lemma IntegralPlace.exists_hyperbolic_basis (h : 2 ≤ card κ) :
    ∃ B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A, Bᴴ * B = planeSumGram 1 := by
  -- Take no additional hyperbolic pairs. The remaining columns form the orthonormal block.
  let ν := Fin (card κ - 2)
  obtain ⟨B, hB, -⟩ := P.exists_split_basis (σ := Empty) (ν := ν)
    (by simpa [ν] using card_eq_card_pair_sum h)
  let cols : Fin 2 ⊕ ν → Fin 2 ⊕ Empty ⊕ ν ⊕ Empty := Sum.map id (Sum.inr ∘ Sum.inl)
  refine ⟨B.submatrix (Equiv.refl κ) cols, ?_⟩
  rw [conjTranspose_submatrix, submatrix_mul_equiv, hB]
  ext (i | i) (j | j) <;> rfl

variable [DecidableEq κ]

/-- Let `A` be a finite place and let `κ` have at least two elements. Let `B` be a basis for the
standard form on `κ → A` with Gram matrix `planeSumGram 1`: a hyperbolic pair, then orthonormal
vectors. It carries the measures `P.quadricMeasure 1 b`, for skew `b`, on the quadrics of norm
`δ⁻¹ b` for `planeSumGram 1` (`δ = P.skewUnit`), to a disintegration of the volume along
`x ↦ x* x`: they are its fiber measures on the quadrics `x* x = δ⁻¹ b`. -/
lemma IntegralPlace.isDisintegration_of_hyperbolic_basis (h_rank : 2 ≤ card κ)
    {B : Matrix κ (Fin 2 ⊕ Fin (card κ - 2)) A} (hB : Bᴴ * B = planeSumGram 1) :
    P.IsDisintegration volume (1 : Matrix κ κ A)
      fun b : skewAdjoint A ↦ (P.quadricMeasure 1 b).map (B *ᵥ ·) :=
  have h_gram : Bᴴ * (1 : Matrix κ κ A) * B = planeSumGram 1 := by rw [Matrix.mul_one, hB]
  have h_det : P.modulus (1 : Matrix κ κ A).det = 1 := by simp
  isDisintegration_map_quadricMeasure h_gram (card_eq_card_pair_sum h_rank) h_det
    conjTranspose_one (mul_one 1)

/-- Let A be a finite place, let ζ_R(μ) ≤ 2, and let κ have r + 1 ≥ 2μ + 4 elements. Then the
volume of A^κ disintegrates along the standard form x ↦ x* x into an s-finite kernel l, with l β on
the quadric x* x = δ⁻¹ β for skew β, and for a unit u the set `coordinateBox` of the points y with
all u y_i in R has mass at most ζ_R(μ) |u|^(-r) for each l β. Here R is the ring of integers of A,
δ = `skewUnit`, ζ_R(μ) = `idealZeta R μ` is the sum of [R : I]^(-μ) over the ideals I of finite
index, and |x| = `modulus x` is the factor by which multiplication by x scales the volume of A. -/
theorem IntegralPlace.exists_kernel_isDisintegration_le {μ r : ℕ}
    (hμ : idealZeta P.integers μ ≤ 2) (h_card : card κ = r + 1) (h_rank : 2 * μ + 3 ≤ r) :
    ∃ l : Kernel (skewAdjoint A) (κ → A), IsSFiniteKernel l ∧
      P.IsDisintegration volume (1 : Matrix κ κ A) l ∧
      ∀ (β : skewAdjoint A) (u : Aˣ), l β (coordinateBox κ {x : A | u.val * x ∈ P.integers}) ≤
        idealZeta P.integers μ * (P.modulus u)⁻¹ ^ r := by
  -- A basis of `μ + 2` hyperbolic pairs followed by `r - (2 μ + 3)` orthonormal vectors.
  have h_index : card κ =
      card (Fin 2 ⊕ Fin (μ + 1) ⊕ Fin (r - (2 * μ + 3)) ⊕ Fin (μ + 1)) := by
    simp only [card_sum, card_fin]
    lia
  obtain ⟨B, hB, hB_int⟩ := P.exists_split_basis (σ := Fin (μ + 1))
    (ν := Fin (r - (2 * μ + 3))) h_index
  let S : Matrix (Fin (μ + 1) ⊕ Fin (r - (2 * μ + 3)) ⊕ Fin (μ + 1))
      (Fin (μ + 1) ⊕ Fin (r - (2 * μ + 3)) ⊕ Fin (μ + 1)) A := hyperbolicGram (Fin (μ + 1)) 1
  have hS : Sᴴ = S := by
    simp [S, conjTranspose_hyperbolicGram]
  have hS_sq : S * S = 1 := by simp [S, hyperbolicGram_mul]
  have h_plane : planeSumGram S * planeSumGram S = 1 := by
    simp [fromBlocks_multiply, hS_sq, ← one_fin_two]
  -- The kernel is the image of the measure of the parameters under the flat chart, followed by B.
  obtain ⟨l, h_sfinite, hl⟩ := exists_kernel_eq_map (volume.prod P.skewMeasure)
    (K := fun q : skewAdjoint A ×
        (A × (Fin (μ + 1) ⊕ Fin (r - (2 * μ + 3)) ⊕ Fin (μ + 1) → A)) × skewAdjoint A ↦
      B *ᵥ flatChart S q.1 q.2) (by fun_prop)
  have h_eq : (l : skewAdjoint A → Measure (κ → A)) =
      fun b : skewAdjoint A ↦ (P.quadricMeasure S b).map (B *ᵥ ·) := by
    ext1 b
    rw [hl, Measure.map_map (by fun_prop) (by fun_prop), comp_def]
  have h_dis : P.IsDisintegration volume (1 : Matrix κ κ A) l := by
    rw [h_eq]
    exact isDisintegration_map_quadricMeasure (by rw [Matrix.mul_one, hB]) h_index (by simp) hS
      hS_sq
  refine ⟨l, h_sfinite, h_dis, fun β u ↦ ?_⟩
  -- `B` has an integral left inverse, so it maps into the box only points of the box.
  have h_gram_int : IsIntMatrix P.integers (planeSumGram S) := by
    rintro (i | i | i | i) (j | j | j | j) <;> try fin_cases i <;> try fin_cases j
    all_goals simp [S, hyperbolicGram, Matrix.one_apply]
    all_goals split_ifs <;> simp
  have h_left : planeSumGram S * Bᴴ * B = 1 := by rw [Matrix.mul_assoc, hB, h_plane]
  have h_box : (B *ᵥ ·) ⁻¹' coordinateBox κ {x : A | u.val * x ∈ P.integers} ⊆
      coordinateBox _ {x : A | u.val * x ∈ P.integers} := by
    intro y hy i
    have h_eq : u.val • y = (planeSumGram S * Bᴴ) *ᵥ (u.val • B *ᵥ y) := by
      rw [mulVec_smul, mulVec_mulVec, h_left, one_mulVec]
    have h_int := (h_gram_int.mul hB_int.conjTranspose).mulVec (v := u.val • B *ᵥ y) hy i
    rw [← h_eq] at h_int
    exact h_int
  calc l β (coordinateBox κ {x : A | u.val * x ∈ P.integers})
      = P.quadricMeasure S β ((B *ᵥ ·) ⁻¹' coordinateBox κ {x : A | u.val * x ∈ P.integers}) := by
        rw [h_eq]
        exact map_apply (by fun_prop) (measurableSet_coordinateBox κ u)
    _ ≤ P.quadricMeasure S β (coordinateBox _ {x : A | u.val * x ∈ P.integers}) :=
        measure_mono h_box
    _ ≤ idealZeta P.integers μ * (P.modulus u)⁻¹ ^
          (2 * card (Fin (μ + 1)) + card (Fin (r - (2 * μ + 3))) + 1) :=
        quadricMeasure_coordinateBox_le hμ (by simp) conjTranspose_one β u
    _ = idealZeta P.integers μ * (P.modulus u)⁻¹ ^ r := by
        congr 2
        simp only [card_fin]
        lia

end New.Floors
