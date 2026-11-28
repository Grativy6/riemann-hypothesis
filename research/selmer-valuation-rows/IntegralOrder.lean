import NormalObservers
import SelmerObservation
import Mathlib.Tactic

noncomputable section
open Polynomial New New.Selmer Hearthline.ArithmeticGap Hearthline.ThickPoint
open Hearthline.ValuationRows Hearthline.SelmerObservation Hearthline.NormalObservers

namespace Hearthline.IntegralOrder

/-- Allowed coefficients of an integral polynomial. The symbol t has degree one. -/
def allowed (f : ℤ[X]) : Prop :=
  f.coeff 1 = 0 ∧ (17 : ℤ) ∣ f.coeff 2 ∧ (17 : ℤ) ∣ f.coeff 3 ∧ (289 : ℤ) ∣ f.coeff 5

private theorem coeffs (f g : ℤ[X]) :
    (f*g).coeff 1 = f.coeff 0*g.coeff 1 + f.coeff 1*g.coeff 0 ∧
    (f*g).coeff 2 = f.coeff 0*g.coeff 2 + f.coeff 1*g.coeff 1 + f.coeff 2*g.coeff 0 ∧
    (f*g).coeff 3 = f.coeff 0*g.coeff 3 + f.coeff 1*g.coeff 2 + f.coeff 2*g.coeff 1 + f.coeff 3*g.coeff 0 ∧
    (f*g).coeff 5 = f.coeff 0*g.coeff 5 + f.coeff 1*g.coeff 4 + f.coeff 2*g.coeff 3 +
      f.coeff 3*g.coeff 2 + f.coeff 4*g.coeff 1 + f.coeff 5*g.coeff 0 := by
  simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]

/-- A subring of Z[t], hence a characteristic-zero integral domain. -/
def order : Subring ℤ[X] where
  carrier := {f | allowed f}
  one_mem' := by
    change allowed (Polynomial.monomial 0 (1 : ℤ))
    simp only [allowed, Polynomial.coeff_monomial]
    norm_num [Finsupp.single_apply]
  zero_mem' := by simp [allowed]
  add_mem' := by
    intro f g hf hg
    obtain ⟨f1,f2,f3,f5⟩ := hf
    obtain ⟨g1,g2,g3,g5⟩ := hg
    exact ⟨by simp [f1,g1],by simpa using dvd_add f2 g2,
      by simpa using dvd_add f3 g3,by simpa using dvd_add f5 g5⟩
  neg_mem' := by
    intro f hf
    obtain ⟨f1,f2,f3,f5⟩ := hf
    simpa [allowed] using And.intro f1 ⟨f2,f3,f5⟩
  mul_mem' := by
    intro f g hf hg
    obtain ⟨f1,⟨u,fu⟩,⟨v,fv⟩,⟨w,fw⟩⟩ := hf
    obtain ⟨g1,⟨a,ga⟩,⟨b,gb⟩,⟨c,gc⟩⟩ := hg
    obtain ⟨h1,h2,h3,h5⟩ := coeffs f g
    refine ⟨by rw [h1,f1,g1];ring,⟨f.coeff 0*a+u*g.coeff 0, ?_⟩,
      ⟨f.coeff 0*b+v*g.coeff 0, ?_⟩,⟨f.coeff 0*c+u*b+v*a+w*g.coeff 0, ?_⟩⟩
    · rw [h2,f1,g1,fu,ga]; ring
    · rw [h3,f1,g1,fu,ga,fv,gb]; ring
    · rw [h5,f1,g1,fu,ga,fv,gb,fw,gc]; ring

def e : order := ⟨Polynomial.monomial 2 17, by change allowed _; norm_num [allowed, Polynomial.coeff_monomial]⟩
def f : order := ⟨Polynomial.monomial 3 17, by change allowed _; norm_num [allowed, Polynomial.coeff_monomial]⟩

theorem square_payments : (17 : order) ∣ e*e ∧ (17 : order) ∣ f*f := by
  have c : (17 : ℤ[X]) = Polynomial.monomial 0 17 := by simp
  constructor
  · refine ⟨⟨Polynomial.monomial 4 17, by change allowed _; norm_num [allowed,Polynomial.coeff_monomial]⟩,Subtype.ext ?_⟩
    change Polynomial.monomial 2 (17:ℤ) * Polynomial.monomial 2 17 = (17:ℤ[X]) * Polynomial.monomial 4 17
    rw [c, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]
  · refine ⟨⟨Polynomial.monomial 6 17, by change allowed _; norm_num [allowed,Polynomial.coeff_monomial]⟩,Subtype.ext ?_⟩
    change Polynomial.monomial 3 (17:ℤ) * Polynomial.monomial 3 17 = (17:ℤ[X]) * Polynomial.monomial 6 17
    rw [c, Polynomial.monomial_mul_monomial, Polynomial.monomial_mul_monomial]

/-- If 17 divided the mixed product, coefficient five of the quotient would have to
be 17. Every coefficient in slot five in this ring is a multiple of 289. -/
theorem mixed_unpaid : ¬ (17 : order) ∣ e*f := by
  rintro ⟨v, hv⟩
  have eq := congrArg (fun z : order ↦ z.val.coeff 5) hv
  change (Polynomial.monomial 2 (17:ℤ) * Polynomial.monomial 3 17).coeff 5 =
    ((17:ℤ[X]) * v.val).coeff 5 at eq
  rw [Polynomial.monomial_mul_monomial, show (17:ℤ[X])=Polynomial.C 17 by simp,
    Polynomial.coeff_C_mul] at eq
  norm_num [Polynomial.coeff_monomial] at eq
  obtain ⟨k,hk⟩ := v.property.2.2.2
  omega

theorem not_normal : ¬ IsIntegrallyClosed order := by
  intro normal
  apply mixed_unpaid
  apply (IsIntegrallyClosed.pow_dvd_pow_iff (n := 2) (by decide)).1
  convert mul_dvd_mul square_payments.1 square_payments.2 using 1 <;> ring

end Hearthline.IntegralOrder
