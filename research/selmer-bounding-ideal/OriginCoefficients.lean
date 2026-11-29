import ThreePointBound
import Mathlib.Algebra.MvPolynomial.PDeriv

noncomputable section

namespace New.Selmer.CriticalDepth

open Finset MvPolynomial

variable {R : Type*} [CommRing R] [IsDomain R]

omit [IsDomain R] in
/-- At the origin the value and the two first partials are the constant and linear
coefficients. Every quadratic remainder has zero value and both first partials zero. -/
theorem origin_jet (c a b : R) (F G H : Plane R) :
    eval ![0,0] (jet c a b F G H)=c ∧
    eval ![0,0] (pderiv 0 (jet c a b F G H))=a ∧
    eval ![0,0] (pderiv 1 (jet c a b F G H))=b := by
  simp [jet,pderiv_X]

theorem three_iff_linear_coefficients {q : R} (nz : q≠0) (P : Plane R) :
    threeReadings q P ↔
      q^2 ∣ eval ![0,0] P ∧ q ∣ eval ![0,0] (pderiv 0 P) ∧ q ∣ eval ![0,0] (pderiv 1 P) := by
  constructor
  · intro good
    obtain ⟨c,a,b,F,G,H,rfl⟩ := scaled_of_three nz P good
    obtain ⟨hc,ha,hb⟩ := origin_jet (q^2*c) (q*a) (q*b) F G H
    unfold scaledJet
    rw [hc,ha,hb]
    exact ⟨dvd_mul_right _ _,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · obtain ⟨c,a,b,F,G,H,rfl⟩ := expand_plane P
    obtain ⟨hc,ha,hb⟩ := origin_jet c a b F G H
    rw [hc,ha,hb]
    rintro ⟨⟨u,rfl⟩,⟨v,rfl⟩,⟨w,rfl⟩⟩
    refine ⟨by simp [jet],?_,?_⟩
    · refine ⟨u+v+eval ![q,0] F,?_⟩
      simp [jet];ring
    · refine ⟨u+w+eval ![0,q] H,?_⟩
      simp [jet];ring

/-- The successful root polynomial overshoots by exactly one valuation step at the
ordinary point (0,2023) once M≥2. -/
theorem excess_at_integer_point :
    (17^4+8*0^2+11*0*2023+9*2023^2 : ℕ)=17^5*26 ∧ 2023=289*7 ∧ ¬17∣26 := by decide

end New.Selmer.CriticalDepth
