import PolynomialBench
import New.Congruences.Selmer.Line

noncomputable section

namespace New.Selmer.CriticalDepth

open MvPolynomial Module IsDiscreteValuationRing

variable {R : Type} [CommRing R] [DVR R]

private theorem pair_min (a b : R) : ∃ t : R, t ∣ a ∧ t ∣ b ∧
    addVal R t = min (addVal R a) (addVal R b) := by
  rcases ValuationRing.dvd_total a b with h | h
  · exact ⟨a,dvd_rfl,h,(min_eq_left (addVal_le_iff_dvd.2 h)).symm⟩
  · exact ⟨b,h,dvd_rfl,(min_eq_right (addVal_le_iff_dvd.2 h)).symm⟩

variable [CharZero R] {E n : Type} [Field E] [EmbeddedNumberField E] [Fintype n] [DecidableEq n]
  {q : ℕ} (p M : ℕ) (lam : Fin 2 → Gal(Ω/E) →* Multiplicative (ZMod q))
  (ρ : Gal(Ω/E) →* Matrix n n R) (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n R))

/-- Once the finite length is twice the common depth, the project's quantifier over every
point, coefficient map and DVR can be tested at three ordinary points of the source ring. -/
theorem bounds_iff_three {b : R} (hb : b ≠ 0) (P : Plane R)
    (model : ∀ (A : Type) [CommRing A] [DVR A] [CharZero A] (e : R →+* A) (x : Fin 2 → A),
      length A (selmerAtPoint p M lam ρ S L e x) =
        2 * min (addVal A (e b)) (min (addVal A (x 0)) (addVal A (x 1)))) :
    BoundsSelmer p M lam ρ S L P ↔ threeReadings b P := by
  constructor
  · intro bound
    have test (x : Fin 2 → R) (h₀ : b ∣ x 0) (h₁ : b ∣ x 1) : b^2 ∣ eval x P := by
      have atPoint := bound R (RingHom.id R) x
      rw [model, RingHom.id_apply,min_eq_left (le_min (addVal_le_iff_dvd.2 h₀) (addVal_le_iff_dvd.2 h₁))] at atPoint
      apply addVal_le_iff_dvd.1
      rw [addVal_pow,nsmul_eq_mul]
      exact atPoint
    exact ⟨test _ (by simp) (by simp),test _ (by simp) (by simp),test _ (by simp) (by simp)⟩
  · intro three A _ _ _ e x
    obtain ⟨a,h₀,h₁,ha⟩ := pair_min (x 0) (x 1)
    obtain ⟨t,ht,hta,hmin⟩ := pair_min (e b) a
    have div := dvd_eval_of_three hb P three e x t ht (hta.trans h₀) (hta.trans h₁)
    have val := (addVal_le_iff_dvd (R := A)).2 div
    rw [addVal_pow,nsmul_eq_mul] at val
    rwa [model,← ha,← hmin]

/-- The full ideal of universal point bounds when the arithmetic length hypothesis holds. -/
theorem bounds_iff_square {b : R} (hb : b ≠ 0) (P : Plane R)
    (model : ∀ (A : Type) [CommRing A] [DVR A] [CharZero A] (e : R →+* A) (x : Fin 2 → A),
      length A (selmerAtPoint p M lam ρ S L e x) =
        2 * min (addVal A (e b)) (min (addVal A (x 0)) (addVal A (x 1)))) :
    BoundsSelmer p M lam ρ S L P ↔ P ∈ (boundGenerators b)^2 :=
  (bounds_iff_three p M lam ρ S L hb P model).trans (three_iff_ideal hb P)

section Necessity
omit [CharZero R]

private theorem not_square_self {b : R} (nz : b ≠ 0) (nu : ¬ IsUnit b) : ¬ b^2 ∣ b := by
  intro h
  have step : b*b ∣ b*1 := by simpa [pow_two] using h
  exact nu (isUnit_iff_dvd_one.2 ((mul_dvd_mul_iff_left nz).1 step))

/-- For any two proposed fixed tests over the source DVR there is an affine line
passing through both whose polynomial fails the three-point criterion. -/
theorem two_source_points_miss {b : R} (nz : b ≠ 0) (nu : ¬IsUnit b) (x y : Fin 2 → R) :
    ∃ P : Plane R, eval x P=0 ∧ eval y P=0 ∧ ¬threeReadings b P := by
  have ns := not_square_self nz nu
  rcases ValuationRing.dvd_total (y 0-x 0) (y 1-x 1) with h | h
  · obtain ⟨a,ha⟩ := h
    let P : Plane R := (X 1-C (x 1)) - C a*(X 0-C (x 0))
    refine ⟨P,by simp [P],?_,?_⟩
    · simp only [P,map_sub,map_mul,eval_X,eval_C]
      linear_combination ha
    · intro pass
      have div := dvd_sub pass.2.2 pass.1
      apply ns
      convert div using 1
      simp [P]
  · obtain ⟨a,ha⟩ := h
    let P : Plane R := (X 0-C (x 0)) - C a*(X 1-C (x 1))
    refine ⟨P,by simp [P],?_,?_⟩
    · simp only [P,map_sub,map_mul,eval_X,eval_C]
      linear_combination ha
    · intro pass
      have div := dvd_sub pass.2.1 pass.1
      apply ns
      convert div using 1
      simp [P]

end Necessity
end New.Selmer.CriticalDepth
