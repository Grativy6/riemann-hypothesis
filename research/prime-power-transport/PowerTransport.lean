import New.Congruences.Selmer.GeneralTheorem
import Lib.General.NumberTheory.GaussValuation
import Lib.General.NumberTheory.PadicLimitsValuation

noncomputable section

namespace New.Selmer.PowerTransport

open Finset
open scoped ENNReal NNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ]

/-- On elements strictly congruent to one, a power prime to the residue characteristic
preserves the distance to one exactly. -/
theorem ellVal_pow_sub_one_eq {z : intQpBar ℓ} {d : ℕ}
    (hz : 0 < ellVal (z - 1).val) (hd : ¬ ℓ ∣ d) :
    ellVal (z ^ d - 1).val = ellVal (z - 1).val := by
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ dvd_zero _)
  have hnat : ellVal (d : intQpBar ℓ).val = 0 := by
    change ellVal (ℓ := ℓ) (d : PadicAlgCl ℓ) = 0
    simp [ellVal_natCast hd0, Nat.padicValNat_def, multiplicity_eq_zero_of_not_dvd hd]
  have hdiv : z - 1 ∣ ∑ i ∈ range d, (z ^ i - 1) :=
    dvd_sum fun i _ ↦ sub_one_dvd_pow_sub_one z i
  have hpos := hz.trans_le (dvd_iff_ellVal_le.1 hdiv)
  have hsum : ellVal (∑ i ∈ range d, z ^ i).val = 0 := by
    rw [show ∑ i ∈ range d, z ^ i = ∑ i ∈ range d, (z ^ i - 1) + d by simp,
      ellVal_add_eq_min_of_ne (by rw [hnat]; exact ne_of_gt hpos), hnat, min_eq_right zero_le]
  rw [← geom_sum_mul, ellVal_val_mul, hsum, zero_add]

/-- Every point of positive depth lifts through any prime-to-ℓ power with its full depth. -/
theorem exists_coprime_lift {x : intQpBar ℓ} {ρ : ℚ≥0} {d : ℕ}
    (hρ : 0 < ρ) (hx : (ρ : ℝ≥0) ≤ ellVal x.val) (hd : ¬ ℓ ∣ d) :
    ∃ u : intQpBar ℓ, (1 + u) ^ d - 1 = x ∧ ellVal u.val = ellVal x.val := by
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ dvd_zero _)
  obtain ⟨u, hu, hbound⟩ := exists_one_add_pow_eq (m := d) (j := d) ⟨Nat.one_le_iff_ne_zero.2 hd0, le_rfl⟩ hx
  have hdpos : 0 < (d : ℚ≥0) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
  have hpos' : (0 : ℝ≥0) < (↑(ρ / d) : ℝ≥0) := by exact_mod_cast div_pos hρ hdpos
  have hpos : 0 < ellVal (1 + u - 1).val := by
    rw [add_sub_cancel_left]
    exact (ENNReal.coe_pos.2 hpos').trans_le hbound
  have hval := ellVal_pow_sub_one_eq hpos hd
  rw [hu, add_sub_cancel_left] at hval
  exact ⟨u, hu, hval.symm⟩

/-- If the exponent is `q * d` with `ℓ ∤ d`, one only has to pay for `q` in the uniform
positive-depth estimate. Taking `q = ℓ ^ padicValNat ℓ j` gives the prime-part bound. -/
theorem exists_factored_lift {x : intQpBar ℓ} {ρ : ℚ≥0} {q d : ℕ}
    (hρ : 0 < ρ) (hx : (ρ : ℝ≥0) ≤ ellVal x.val) (hq : q ≠ 0) (hd : ¬ ℓ ∣ d) :
    ∃ u : intQpBar ℓ, (1 + u) ^ (d * q) - 1 = x ∧ (↑(ρ / q) : ℝ≥0) ≤ ellVal u.val := by
  obtain ⟨v, hv, hvρ⟩ := exists_one_add_pow_eq (m := q) (j := q) ⟨Nat.one_le_iff_ne_zero.2 hq, le_rfl⟩ hx
  obtain ⟨u, hu, hval⟩ := exists_coprime_lift (by positivity : 0 < ρ / q) hvρ hd
  refine ⟨u, ?_, hvρ.trans_eq hval.symm⟩
  rw [pow_mul, show (1 + u) ^ d = 1 + v by rw [← hu]; abel, hv]

/-- Pulling back by a positive exponent only costs its prime-power factor in the
uniform positive-depth estimate. -/
theorem exists_prime_part_lift {x : intQpBar ℓ} {ρ : ℚ≥0} {j : ℕ}
    (hρ : 0 < ρ) (hx : (ρ : ℝ≥0) ≤ ellVal x.val) (hj : j ≠ 0) :
    ∃ u : intQpBar ℓ, (1 + u) ^ j - 1 = x ∧
      (↑(ρ / (ℓ ^ padicValNat ℓ j : ℕ)) : ℝ≥0) ≤ ellVal u.val := by
  have hp : ℓ.Prime := Fact.out
  simpa only [Nat.divMaxPow_mul_pow_padicValNat] using
    exists_factored_lift (q := ℓ ^ padicValNat ℓ j) (d := j.divMaxPow ℓ)
      hρ hx (pow_ne_zero _ hp.ne_zero) (Nat.not_dvd_divMaxPow hp.one_lt hj)

/-- For a root of prime-power order the order test determines when the value is infinite. In the
other case the prime part of the exponent multiplies the depth. -/
theorem ellVal_pow_sub_one_split {ζ : intQpBar ℓ} {h j : ℕ} (hζ : ζ ^ ℓ ^ h = 1) :
    ellVal (ζ ^ j - 1).val = if orderOf ζ ∣ j then ⊤ else
      (ℓ ^ padicValNat ℓ j : ℕ) * ellVal (ζ - 1).val := by
  classical
  split_ifs with hj
  · rw [orderOf_dvd_iff_pow_eq_one.1 hj, sub_self]
    exact ellVal_zero
  · have hp : ℓ.Prime := Fact.out
    have hj0 : j ≠ 0 := fun h0 ↦ hj (h0 ▸ dvd_zero _)
    obtain ⟨k, -, hk⟩ : ∃ k ≤ h, orderOf ζ = ℓ ^ k :=
      (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hζ)
    obtain _ | k := k
    · exact (hj (by simp [hk])).elim
    have hdiv : ℓ ^ padicValNat ℓ j ∣ j := by
      rw [Nat.padicValNat_def]
      exact pow_multiplicity_dvd ℓ j
    have hlt : padicValNat ℓ j < k + 1 := by
      by_contra! he
      exact hj (hk ▸ (pow_dvd_pow ℓ he).trans hdiv)
    have hprim : IsPrimitiveRoot ζ (ℓ ^ (k + 1)) := by
      simpa [hk] using IsPrimitiveRoot.orderOf ζ
    rw [ellVal_pow_sub_one_of_isPrimitiveRoot hprim hj0 (Nat.le_of_lt_succ hlt),
      ellVal_sub_one_of_isPrimitiveRoot hprim]

end New.Selmer.PowerTransport

namespace New.Selmer.TwistPolynomials

open Finset
open scoped NNReal ENNReal NNRat

variable {ℓ : ℕ} [ThePrime ℓ] {E : Type} [Field E] [EmbeddedNumberField E] [NumberField.IsCMField E]
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)} {ι κ : Type} {n : ι → Type}
  [∀ i : ι, Fintype (n i)] [∀ i : ι, DecidableEq (n i)] {O : CoeffRing ℓ}
  {T : ∀ i : ι, SelmerDatum ℓ S₀ g₀ O.val (n i)} {Y : κ → StickelbergerSystem ℓ S₀ g₀}
  {s₀ N : ℕ} {r : ℚ≥0} (X : TwistPolynomials T Y s₀ r N) {ζ : X.auxPrimes → intQpBar ℓ}

/-- At either place of the conjugate pair, every inertia element reads only this coordinate. -/
theorem twist_apply_at_inertia
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (v : X.auxPrimes) {w : FinPlace E} (hw : w = v ∨ w = star (v : FinPlace E))
    {g : Gal(Ω/E)} (hg : g ∈ inertiaAbove {w}) :
    X.twist hζ g = (ζ v : PadicAlgCl ℓ) ^ (X.primeChar v g).toAdd.val := by
  classical
  obtain ⟨w', rfl, A, hA, hg⟩ := hg
  have h_other (u : X.auxPrimes) (hu : u ≠ v) : X.primeChar u g = 1 := by
    refine (X.isFromU1_primeChar u).eq_one_of_mem_inertiaAbove g ⟨w', ?_, A, hA, hg⟩
    obtain ⟨-, -, h_out : star v.val ∉ X.auxPrimes, -⟩ := X.auxiliary v v.property
    have h_ne : v.val ≠ u.val := Subtype.coe_ne_coe.2 hu.symm
    have h_star : star v.val ≠ u.val := (ne_of_mem_of_not_mem u.property h_out).symm
    rcases hw with rfl | rfl <;> simp [Set.conjClosure, h_ne, h_star]
  rw [twist_apply, Fintype.prod_eq_single v fun u hu ↦ by simp [h_other u hu]]

/-- A tame generator has exactly the coordinate depth, at either of the two conjugate places. -/
theorem ellVal_twist_tameGenerator_sub_one_eq
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) (v : X.auxPrimes) {w : FinPlace E}
    (hw : w = v ∨ w = star (v : FinPlace E)) {A : ClosurePlace} (hA : IsPlaceOver A w)
    {γ : inertiaGroup Gal(Ω/E) A} (hγ : IsTameGenerator γ) :
    ellVal (X.twist hζ γ - 1) = ellVal (ζ v - 1).val := by
  refine le_antisymm (X.ellVal_twist_tameGenerator_sub_one_le hζ hS₀ v hw hA hγ) (ellVal_le_ellVal ?_)
  rw [X.twist_apply_at_inertia hζ v hw (g := γ) ⟨w, rfl, A, hA, γ.property⟩]
  simpa only [AddSubgroupClass.coe_sub, OneMemClass.coe_one] using
    TauCeti.norm_pow_sub_one_le_norm_sub_one (norm_coe_le_one (ζ v)) (X.primeChar v γ).toAdd.val

open scoped Classical in
/-- Summing over the two places over each auxiliary coordinate gives exactly two copies
of its depth. The two sets of places are disjoint by the auxiliary-prime condition. -/
theorem sum_ellVal_twist_tameGenerator_sub_one_eq
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀)
    {A : FinPlace E → ClosurePlace} (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w)
    {γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w)}
    (hγ : ∀ w : FinPlace E, IsTameGenerator (γ w)) :
    ∑ w ∈ X.auxPrimes ∪ X.auxPrimes.image star, ellVal (X.twist hζ (γ w) - 1) =
      2 * ∑ v : X.auxPrimes, ellVal (ζ v - 1).val := by
  classical
  let read (w : FinPlace E) := ellVal (X.twist hζ (γ w) - 1)
  change ∑ w ∈ X.auxPrimes ∪ X.auxPrimes.image star, read w = _
  have hdis : Disjoint X.auxPrimes (X.auxPrimes.image star) := by
    refine disjoint_left.2 fun w hw hw' ↦ ?_
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hw'
    obtain ⟨-, -, hstar, -⟩ := X.auxiliary v hv
    exact hstar hw
  have sum_read (f : FinPlace E → FinPlace E) (hf : ∀ v : X.auxPrimes,
      f v = v ∨ f v = star (v : FinPlace E)) :
      ∑ w ∈ X.auxPrimes, read (f w) = ∑ v : X.auxPrimes, ellVal (ζ v - 1).val := by
    rw [← X.auxPrimes.sum_attach (fun w ↦ read (f w))]
    exact sum_congr rfl fun v _ ↦ X.ellVal_twist_tameGenerator_sub_one_eq hζ hS₀ v (hf v)
      (hA _) (hγ _)
  rw [sum_union hdis, sum_image fun _ _ _ _ h ↦ star_injective h, two_mul]
  exact congrArg₂ (· + ·) (sum_read id (fun _ ↦ .inl rfl)) (sum_read star (fun _ ↦ .inr rfl))

open scoped Classical in
/-- For each power of the actual constructed character, every local summand is determined
by the order and depth of its own coordinate. -/
theorem sum_ellVal_twist_pow_tameGenerator_eq
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀)
    {A : FinPlace E → ClosurePlace} (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w)
    {γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w)}
    (hγ : ∀ w : FinPlace E, IsTameGenerator (γ w)) (j : ℕ) :
    ∑ w ∈ X.auxPrimes ∪ X.auxPrimes.image star, ellVal ((X.twist hζ ^ j) (γ w) - 1) =
      2 * ∑ v : X.auxPrimes, if orderOf (ζ v) ∣ j then ⊤ else
        (ℓ ^ padicValNat ℓ j : ℕ) * ellVal (ζ v - 1).val := by
  classical
  rw [X.twist_pow hζ j, X.sum_ellVal_twist_tameGenerator_sub_one_eq _ hS₀ hA hγ]
  congr 1
  apply sum_congr rfl
  intro v _
  simpa only [Pi.pow_apply] using
    (PowerTransport.ellVal_pow_sub_one_split (j := j) (ζ := ζ v) (h := N) (Subtype.ext (hζ v)))

open scoped Classical in
/-- A nonempty set of auxiliary primes in the prime-power construction has a strictly
positive total cost. This applies even when a coordinate equals one. -/
theorem sum_ellVal_twist_tameGenerator_pos
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) (hne : X.auxPrimes.Nonempty)
    {A : FinPlace E → ClosurePlace} (hA : ∀ w : FinPlace E, IsPlaceOver (A w) w)
    {γ : ∀ w : FinPlace E, inertiaGroup Gal(Ω/E) (A w)}
    (hγ : ∀ w : FinPlace E, IsTameGenerator (γ w)) :
    0 < ∑ w ∈ X.auxPrimes ∪ X.auxPrimes.image star, ellVal (X.twist hζ (γ w) - 1) := by
  classical
  rw [X.sum_ellVal_twist_tameGenerator_sub_one_eq hζ hS₀ hA hγ]
  obtain ⟨v, hv⟩ := hne
  let u : X.auxPrimes := ⟨v, hv⟩
  have hpos : 0 < ellVal (ζ u - 1).val := by
    have hp : ℓ.Prime := Fact.out
    have hpow : ζ u ^ ℓ ^ N = 1 := Subtype.ext (hζ u)
    obtain ⟨k, -, hk⟩ : ∃ k ≤ N, orderOf (ζ u) = ℓ ^ k :=
      (Nat.dvd_prime_pow hp).1 (orderOf_dvd_of_pow_eq_one hpow)
    cases k with
    | zero => simp [orderOf_eq_one_iff.1 (hk.trans (pow_zero ℓ)), ellVal_zero]
    | succ k =>
      have hprim : IsPrimitiveRoot (ζ u) (ℓ ^ (k + 1)) := by simpa [hk] using IsPrimitiveRoot.orderOf (ζ u)
      rw [ellVal_sub_one_of_isPrimitiveRoot hprim]
      exact ENNReal.inv_pos.2 (by simp)
  have hs : 0 < ∑ v : X.auxPrimes, ellVal (ζ v - 1).val :=
    hpos.trans_le (single_le_sum (f := fun v : X.auxPrimes ↦ ellVal (ζ v - 1).val)
      (fun _ _ ↦ zero_le) (mem_univ u))
  rw [two_mul]
  exact hs.trans_le (le_add_of_nonneg_right zero_le)

/-- With nonempty auxiliary support the zero-error endpoint is impossible for this
prime-power twist, for any choice of the root coordinates. -/
theorem not_isSmallTwist_zero
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) (hne : X.auxPrimes.Nonempty) :
    ¬ IsSmallTwist T Y 0 X.auxPrimes (X.twist hζ) := by
  intro h
  let A (w : FinPlace E) := New.placeOver w
  have hA (w : FinPlace E) : IsPlaceOver (A w) w := FinPlace.isPlaceOver_placeOver w
  have hpos := X.sum_ellVal_twist_tameGenerator_pos hζ hS₀ hne hA
    (fun w ↦ (hA w).isTameGenerator_tameGenerator)
  exact (not_le_of_gt hpos) (by simpa using h.sum_ellVal_tameGenerator_sub_one_le A hA)

open scoped Classical in
/-- The finite error budget may be spent unevenly across the actual coordinates. A finite
total also forces every coordinate to be ramified. -/
theorem isSmallTwist_twist_of_total
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (hS₀ : placesDividing E ℓ ⊆ S₀) {ε : ℝ≥0} (hε : ε < 1)
    (htotal : 2 * ∑ v : X.auxPrimes, ellVal (ζ v - 1).val ≤ ε)
    (h_datum : ∀ i : ι,
      ellVal (MvPolynomial.eval (fun v : X.auxPrimes ↦ ζ v - 1) (X.datumPoly i)).val ≤
        O.normLength (T i).β + ε)
    (h_system : ∀ k : κ,
      ellVal (MvPolynomial.eval (fun v : X.auxPrimes ↦ ζ v - 1) (X.systemPoly k)).val ≤
        (Y k).β + ε) :
    IsSmallTwist T Y ε X.auxPrimes (X.twist hζ) where
  isFromU1 := X.isFromU1_twist hζ
  ramified v hv := by
    classical
    let u : X.auxPrimes := ⟨v, hv⟩
    obtain ⟨g, hg, hvalue⟩ := X.exists_mem_inertiaAbove_twist_eq hζ u (.inl rfl)
    have hu : ellVal (ζ u - 1).val ≤ ∑ w : X.auxPrimes, ellVal (ζ w - 1).val :=
      single_le_sum (f := fun w : X.auxPrimes ↦ ellVal (ζ w - 1).val) (fun _ _ ↦ zero_le) (mem_univ u)
    rw [two_mul] at htotal
    have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top ((hu.trans (le_add_of_nonneg_right zero_le)).trans htotal)
    exact ⟨g, hg, by simpa [hvalue, ellVal_eq_top_iff, sub_eq_zero] using hfin⟩
  length_le i := by
    have hlt : O.normLength (T i).β + ε < O.normLength (T i).β + 1 :=
      ENNReal.add_lt_add_left (normLength_ne_top (T i).β_ne_top) (mod_cast hε)
    exact (X.length_le ζ hζ i ((h_datum i).trans_lt hlt)).mono (h_datum i)
  ellVal_value_le k := (congrArg ellVal (X.groupRingEval_eq_eval ζ hζ k)).trans_le (h_system k)
  sum_le_of_isTameGenerator _ hA _ hγ :=
    (X.sum_ellVal_twist_tameGenerator_sub_one_eq hζ hS₀ hA hγ).trans_le htotal

end New.Selmer.TwistPolynomials
