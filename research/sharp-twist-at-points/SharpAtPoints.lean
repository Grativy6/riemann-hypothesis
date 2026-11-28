import Lib.General.Algebra.SharpMinors
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic

noncomputable section
open New IsDiscreteValuationRing IsLocalRing Polynomial

namespace Hearthline.SharpAtPoints

variable {R : Type} [CommRing R] [DVR R]

def reading (a x : R) := min (addVal R a) (addVal R x)
def bounds (a : R) (P : R[X]) := ∀ x, reading a x ≤ addVal R (P.eval x)
def sharpOn (a : R) (S : Set R) (P : R[X]) :=
  bounds a P ∧ ∀ x ∈ S, addVal R (P.eval x) = reading a x

theorem at_multiple (a y : R) : reading a (a*y) = addVal R a :=
  min_eq_left (addVal_le_iff_dvd.2 (dvd_mul_right a y))

theorem at_shallow {a x : R} (h : ¬a ∣ x) : reading a x = addVal R x :=
  min_eq_right (addVal_le_iff_dvd.2 ((ValuationRing.dvd_total x a).resolve_right h))

omit [DVR R] in
theorem first_step (P : R[X]) (x : R) : P.eval x = P.coeff 0 + x * P.divX.eval x := by
  calc P.eval x = (X * P.divX + C (P.coeff 0)).eval x :=
        congrArg (fun Q : R[X] ↦ Q.eval x) (X_mul_divX_add P).symm
    _ = _ := by rw [eval_add, eval_mul, eval_X, eval_C, add_comm]

/-- Every upper-bound polynomial is recognized by a single coefficient. -/
theorem bounds_iff (a : R) (P : R[X]) : bounds a P ↔ a ∣ P.coeff 0 := by
  constructor
  · intro h
    apply addVal_le_iff_dvd.1
    simpa only [reading,addVal_zero,min_eq_left le_top,first_step P,zero_mul,add_zero] using h 0
  · intro h x
    rw [first_step]
    exact (le_min ((min_le_left _ _).trans (addVal_le_iff_dvd.2 h))
      ((min_le_right _ _).trans (addVal_le_iff_dvd.2 (dvd_mul_right ..)))).trans addVal_add

theorem exact_factor {a c : R} (ha : a ≠ 0) : addVal R (a*c) = addVal R a ↔ IsUnit c := by
  constructor
  · intro eq
    obtain ⟨b,hb⟩ := (addVal_le_iff_dvd.1 eq.le : a*c ∣ a)
    refine isUnit_iff_dvd_one.2 ⟨b,mul_left_cancel₀ ha ?_⟩
    simpa [mul_assoc] using hb
  · intro h
    rw [addVal_mul,addVal_eq_zero_iff.2 h,add_zero]

private theorem residue_zero {x : R} (h : ¬IsUnit x) : residue R x = 0 := by
  by_contra ne
  exact h ((residue_ne_zero_iff_isUnit _).1 ne)

private theorem multiple_of_shallow {a x : R} (h : ¬a ∣ x) :
    ∃ k : R, a = x*k ∧ ¬IsUnit k := by
  obtain ⟨k,eq⟩ := (ValuationRing.dvd_total x a).resolve_right h
  refine ⟨k,eq,?_⟩
  rintro ⟨u,hu⟩
  exact h ⟨↑u⁻¹,by rw [eq,←hu];simp [mul_assoc]⟩

private theorem missing_necessary {a : R} (ha : a ≠ 0) (han : ¬IsUnit a)
    {S : Set R} {P : R[X]} (hP : sharpOn a S P) {x : R} (hx : x ∈ S)
    (hxn : ¬IsUnit x) (hxa : ¬a ∣ x) :
    ∃ c : R, ∀ y, a*y ∈ S → IsUnit (y-c) := by
  obtain ⟨c,hc⟩ := (bounds_iff a P).1 hP.1
  let d := P.divX.coeff 0
  let Q := P.divX.divX
  have expand (w : R) : P.eval w = a*c + w*(d+w*Q.eval w) := by
    rw [first_step P,first_step P.divX,hc]
  obtain ⟨k,hk,nk⟩ := multiple_of_shallow hxa
  have x_ne : x ≠ 0 := fun eq ↦ hxa (eq ▸ dvd_zero a)
  have slope : IsUnit (k*c + d + x*Q.eval x) := by
    apply (exact_factor x_ne).1
    rw [← at_shallow hxa,← hP.2 x hx,expand,hk]
    congr 1
    ring
  have d_unit : residue R d ≠ 0 := by
    simpa [residue_zero nk,residue_zero hxn] using (residue_ne_zero_iff_isUnit _).2 slope
  obtain ⟨cut,hcut⟩ := residue_surjective (R := R) (-(residue R c) / residue R d)
  refine ⟨cut,fun y hy ↦ (residue_ne_zero_iff_isUnit _).1 ?_⟩
  intro zero
  have at_cut : residue R y = residue R cut := sub_eq_zero.1 (by simpa using zero)
  have deep : IsUnit (c + y*(d+(a*y)*Q.eval (a*y))) := by
    apply (exact_factor ha).1
    rw [← at_multiple a y,← hP.2 _ hy,expand]
    congr 1
    ring
  apply (residue_ne_zero_iff_isUnit _).2 deep
  simp only [map_add,map_mul,residue_zero han,zero_mul,add_zero,at_cut,hcut]
  field_simp
  ring

/-- If the deep readings miss one residue, a translate of X is sharp at them all.
It is sharp automatically at every shallower point. -/
theorem shifted_linear {a : R} {S : Set R} (c : R)
    (missing : ∀ y, a*y ∈ S → IsUnit (y-c)) : sharpOn a S (X - C (a*c)) := by
  refine ⟨(bounds_iff _ _).2 (by simp),fun x hx ↦ ?_⟩
  simp only [eval_sub,eval_X,eval_C]
  by_cases h : a ∣ x
  · obtain ⟨y,rfl⟩ := h
    rw [← mul_sub,at_multiple,addVal_mul,addVal_eq_zero_iff.2 (missing y hx),add_zero]
  · obtain ⟨k,hk,nk⟩ := multiple_of_shallow h
    have unit : IsUnit (1-k*c) := (residue_ne_zero_iff_isUnit _).1 (by simp [residue_zero nk])
    rw [at_shallow h,hk,show x-(x*k)*c=x*(1-k*c) by ring,addVal_mul,addVal_eq_zero_iff.2 unit,add_zero]

/-- Units and multiples of a nonunit a always share the polynomial a + X². -/
theorem square_choice {a : R} (han : ¬IsUnit a) {S : Set R}
    (no_mid : ∀ x ∈ S, IsUnit x ∨ a ∣ x) : sharpOn a S (C a + X^2) := by
  refine ⟨(bounds_iff _ _).2 (by simp),fun x hx ↦ ?_⟩
  simp only [eval_add,eval_C,eval_pow,eval_X]
  rcases no_mid x hx with ux | ⟨y,rfl⟩
  · have unit : IsUnit (a+x^2) := (residue_ne_zero_iff_isUnit _).1 <| by
      simp [residue_zero han,(residue_ne_zero_iff_isUnit _).2 ux]
    simp [reading,addVal_eq_zero_iff.2 ux,addVal_eq_zero_iff.2 unit]
  · have unit : IsUnit (1+a*y^2) := (residue_ne_zero_iff_isUnit _).1 (by simp [residue_zero han])
    rw [at_multiple,show a+(a*y)^2=a*(1+a*y^2) by ring,addVal_mul,addVal_eq_zero_iff.2 unit,add_zero]

/-- Exact criterion on an arbitrary set of points of one DVR. The same polynomial
must be an upper bound on every point, including those outside S. -/
theorem exists_sharp_iff {a : R} (ha : a ≠ 0) (han : ¬IsUnit a) (S : Set R) :
    (∃ P : R[X], sharpOn a S P) ↔
      (∀ x ∈ S, IsUnit x ∨ a ∣ x) ∨ (∃ c : R, ∀ y, a*y ∈ S → IsUnit (y-c)) := by
  constructor
  · rintro ⟨P,hP⟩
    by_cases all : ∀ x ∈ S, IsUnit x ∨ a ∣ x
    · exact Or.inl all
    · push Not at all
      obtain ⟨x,hx,hxn,hxa⟩ := all
      exact Or.inr (missing_necessary ha han hP hx hxn hxa)
  · rintro (all | ⟨c,missing⟩)
    · exact ⟨_,square_choice han all⟩
    · exact ⟨_,shifted_linear c missing⟩

end Hearthline.SharpAtPoints
