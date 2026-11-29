import PolynomialBench
import Mathlib.RingTheory.AdjoinRoot

noncomputable section

namespace New.Selmer.CriticalDepth

open Module MvPolynomial

variable {R A : Type*} [CommRing R] [IsDomain R] [CommRing A] [Algebra R A]

/-- Three source-ring coefficients can be inspected at one point over a cubic algebra.
In the power basis their coordinates stay independent even modulo the square of q. -/
theorem one_cubic_reading {t : A} (B : Basis (Fin 3) R A)
    (b₀ : B 0 = 1) (b₁ : B 1 = t) (b₂ : B 2 = t^2)
    {q : R} (hq : q≠0) (P : Plane R) :
    threeReadings q P ↔ (algebraMap R A q)^2 ∣
      eval₂ (algebraMap R A) ![algebraMap R A q*t,algebraMap R A q*t^2] P := by
  let e := algebraMap R A
  let x : Fin 2 → A := ![e q*t,e q*t^2]
  constructor
  · intro three
    exact dvd_eval_of_three hq P three e x (e q) dvd_rfl (dvd_mul_right _ _) (dvd_mul_right _ _)
  · intro read
    obtain ⟨c,a,b,r,s,v,rfl⟩ := expand_plane P
    let rest := t^2*eval₂ e x r + t^3*eval₂ e x s + t^4*eval₂ e x v
    have decomp : eval₂ e x (jet c a b r s v) =
        e c+e (q*a)*t+e (q*b)*t^2+(e q)^2*rest := by
      simp only [jet,eval₂_add,eval₂_mul,eval₂_pow,eval₂_C,eval₂_X,map_mul]
      change e c+e a*(e q*t)+e b*(e q*t^2)+(e q*t)^2*eval₂ e x r+
        (e q*t)*(e q*t^2)*eval₂ e x s+(e q*t^2)^2*eval₂ e x v = _
      dsimp only [rest]
      ring
    change (e q)^2 ∣ eval₂ e x (jet c a b r s v) at read
    rw [decomp] at read
    have first := (dvd_add_left (dvd_mul_right ((e q)^2) rest)).1 read
    obtain ⟨y,hy⟩ := first
    have vector : c • B 0 + (q*a) • B 1 + (q*b) • B 2 = (q^2) • y := by
      simpa only [b₀,b₁,b₂,Algebra.smul_def,map_pow,mul_one] using hy
    have coeff (j : Fin 3) := congrArg (B.coord j) vector
    have h₀ : q^2 ∣ c := ⟨_,by simpa [Basis.coord_apply] using coeff 0⟩
    have h₁ : q*q ∣ q*a := ⟨_,by simpa [Basis.coord_apply,pow_two] using coeff 1⟩
    have h₂ : q*q ∣ q*b := ⟨_,by simpa [Basis.coord_apply,pow_two] using coeff 2⟩
    obtain ⟨a',rfl⟩ := (mul_dvd_mul_iff_left hq).1 h₁
    obtain ⟨b',rfl⟩ := (mul_dvd_mul_iff_left hq).1 h₂
    obtain ⟨c',rfl⟩ := h₀
    refine ⟨?_,?_,?_⟩
    · simp [jet]
    · refine ⟨c'+a'+eval ![q,0] r,?_⟩
      simp [jet];ring
    · refine ⟨c'+b'+eval ![0,q] v,?_⟩
      simp [jet];ring

end New.Selmer.CriticalDepth
