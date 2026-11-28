import New.Congruences.Selmer.GeneralTheorem
import Lib.General.NumberTheory.GaussValuation

noncomputable section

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
    (hS : placesDividing E ℓ ⊆ S₀)
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
    (v : X.auxPrimes) {w : FinPlace E}
    (hw : w = v ∨ w = star (v : FinPlace E)) {A : ClosurePlace} (hA : IsPlaceOver A w)
    {γ : inertiaGroup Gal(Ω/E) A} (hγ : IsTameGenerator γ) :
    ellVal (X.twist hζ γ - 1) = ellVal (ζ v - 1).val := by
  refine le_antisymm (X.ellVal_twist_tameGenerator_sub_one_le hζ hS v hw hA hγ) (ellVal_le_ellVal ?_)
  rw [X.twist_apply_at_inertia hζ v hw (g := γ) ⟨w, rfl, A, hA, γ.property⟩]
  simpa only [AddSubgroupClass.coe_sub, OneMemClass.coe_one] using
    TauCeti.norm_pow_sub_one_le_norm_sub_one (norm_coe_le_one (ζ v)) (X.primeChar v γ).toAdd.val

open scoped Classical in
/-- Summing over the two places over each auxiliary coordinate gives exactly two copies
of its depth. The two sets of places are disjoint by the auxiliary-prime condition. -/
theorem sum_ellVal_twist_tameGenerator_sub_one_eq
    (hS : placesDividing E ℓ ⊆ S₀)
    (hζ : ∀ v : X.auxPrimes, (ζ v : PadicAlgCl ℓ) ^ ℓ ^ N = 1)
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
    exact sum_congr rfl fun v _ ↦ X.ellVal_twist_tameGenerator_sub_one_eq hS hζ v (hf v)
      (hA _) (hγ _)
  rw [sum_union hdis, sum_image fun _ _ _ _ h ↦ star_injective h, two_mul]
  exact congrArg₂ (· + ·) (sum_read id (fun _ ↦ .inl rfl)) (sum_read star (fun _ ↦ .inr rfl))

end New.Selmer.TwistPolynomials
