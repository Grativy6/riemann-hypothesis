import LocalSplitting

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open Polynomial
open scoped Classical
private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

/-- The element that produces the principal ideal above seven. -/
def eta (r : Roots) : Ω := algebraMap E Ω (QuadField.sqrtNegD 7) / (2*r.val+3)

private theorem denominator (r : Roots) :
    (2*r.val+3)*(4*r.val^2-6*r.val-11)=7 := by
  linear_combination 8*root_equation r

theorem eta_denominator (r : Roots) :
    eta r*(2*r.val+3)=algebraMap E Ω (QuadField.sqrtNegD 7) := by
  have nz : 2*r.val+3≠0 := by intro bad;have h := denominator r;rw [bad,zero_mul] at h;norm_num at h
  exact div_mul_cancel₀ _ nz

theorem eta_relation (r : Roots) : (1-(eta r)^2)*r.val=(eta r)^2+3 := by
  have square : (algebraMap E Ω (QuadField.sqrtNegD 7))^2=(-7:Ω) := by
    simpa [map_ofNat] using congrArg (algebraMap E Ω) (QuadField.sqrtNegD_sq 7)
  have nz : 2*r.val+3≠0 := by intro bad;have h := denominator r;rw [bad,zero_mul] at h;norm_num at h
  unfold eta
  field_simp [nz]
  linear_combination 4*root_equation r - (r.val+1)*square

/-- Integral sextic for the actual element of the splitting field, with an explicit
polynomial recovery of the original cubic root. -/
theorem eta_sextic (r : Roots) : (eta r)^6-11*(eta r)^4+67*(eta r)^2+7=0 ∧
    16*r.val=(eta r)^4-10*(eta r)^2+41 := by
  let x := (eta r)^2
  have rel : (1-x)*r.val=x+3 := eta_relation r
  have poly : (x+3)^3-5*(x+3)*(1-x)^2-5*(1-x)^3=0 := by
    rw [←rel];linear_combination (1-x)^3*root_equation r
  have sextic : x^3-11*x^2+67*x+7=0 := by linear_combination poly
  constructor
  · dsimp [x] at sextic;linear_combination sextic
  · have nz : 1-x≠0 := by
      intro eq
      rw [eq,zero_mul] at rel
      have bad : (4:Ω)=0 := by linear_combination eq-rel
      exact (by norm_num : (4:Ω)≠0) bad
    have eq : (1-x)*(16*r.val)=(1-x)*(x^2-10*x+41) := by linear_combination 16*rel+sextic
    have answer := mul_left_cancel₀ nz eq
    dsimp [x] at answer
    linear_combination answer

def etaPolynomial : ℤ[X] := X^6-C 11*X^4+C 67*X^2+C 7

theorem eta_integral (r : Roots) : IsIntegral ℤ (eta r) := by
  refine ⟨etaPolynomial,?_,?_⟩
  · unfold etaPolynomial;monicity!
  · simpa [etaPolynomial,map_ofNat] using (eta_sextic r).1

end New.Selmer.CriticalDepth.Seven
