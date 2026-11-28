import CrossReadings

namespace New.Selmer.LengthAudit.FrobeniusRows

open CrossReadings

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

structure Generator where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

def Generator.eval (v : Generator) (x : ℤ) := v.a + v.b*x + v.c*x^2

/-- Determinant of multiplication by a+b*r+c*r² in the basis 1,r,r², where r³=5r+5. -/
def Generator.norm (x : Generator) :=
  x.a*((x.a+5*x.c)^2-5*x.b*(x.b+x.c)) - 5*x.c*(x.b*(x.a+5*x.c)-5*x.c*(x.b+x.c)) +
    5*x.b*(x.b^2-(x.a+5*x.c)*x.c)

/-- The residue of the local unit part. For a valuation-one input, a lift modulo q²
retains the unit left after dividing by the rational uniformizer q. -/
def localUnit (q : ℕ) (v : Generator) (root : ℤ) : ZMod q :=
  let y := v.eval root
  if y % q = 0 then ((y / q : ℤ) : ZMod q) else (y : ZMod q)

def firstGenerators : List Generator := [⟨51,-34,26⟩, ⟨-276,-126,59⟩, ⟨164,-102,11⟩]
def secondGenerators : List Generator := [⟨-283,-4,111⟩, ⟨247,115,23⟩, ⟨-272,-88,1⟩]
theorem norms :
    firstGenerators.map Generator.norm = [2869771,-2869771,-2869771] ∧
    secondGenerators.map Generator.norm = [12622943,12622943,-12622943] := by decide

namespace first

def roots : List ℤ := [67903, 387238, 2414630]
def lifted : List ℤ := [3350836520175, 4966371554189, 8153963110518]
def expected : List ℕ := [11, 4, 2, 6, 4, 7, 1, 8, 8, 8, 13, 4, 10, 7, 8, 5, 7, 13]
private def bits := [false, true, false, true, false, true, true, false, true, true, false, false, true, false, false, true, false, true]

/-- Each lift is a root modulo q² above the listed distinct simple residue root. -/
theorem lift_data :
    lifted.map (fun r ↦ r % 2869771) = roots ∧ lifted.all (fun r ↦ decide ((r^3-5*r-5) % (2869771^2) = 0)) = true ∧
    roots.all (fun r ↦ decide ((3*r^2-5) % 2869771 ≠ 0)) = true := by decide

theorem valuations :
    (firstGenerators.zipIdx).all (fun pair ↦
      lifted.zipIdx.all (fun x ↦ decide ((pair.1.eval x.1 % 2869771 = 0) ↔ pair.2 = x.2) &&
        decide (pair.1.eval x.1 % (2869771^2) ≠ 0))) = true := by decide

theorem logs :
    (((firstGenerators ++ secondGenerators).flatMap (fun g ↦ lifted.map (localUnit 2869771 g))).map
      (fun u ↦ u^168810)) = expected.map (fun n ↦ (93203 : ZMod 2869771)^n) ∧
    ((2 : ZMod 2869771)^168810 = 93203) ∧
    (((1361 + 450*(1-261465))^2 : ZMod 2869771)^168810 = (93203 : ZMod 2869771)^9) ∧
    ((93203 : ZMod 2869771)^17=1) ∧ ((93203 : ZMod 2869771) ≠ 1) := by
  have expand (b : ZMod 2869771) : b^168810 = binary 1 b (· * ·) bits := by
    have he := binary_spec (1 : ZMod 2869771) b (· * ·) id rfl (fun _ _ ↦ rfl) bits
    rw [show value bits = 168810 by decide] at he
    exact he.symm
  simp_rw [expand]
  decide

end first

namespace second

def roots : List ℤ := [6468336, 7763401, 11014149]
def lifted : List ℤ := [127359240358608, 94208666779985, 97109472823905]
def expected : List ℕ := [7, 16, 8, 6, 3, 5, 10, 7, 14, 14, 7, 13, 16, 10, 8, 3, 10, 4]
private def bits := [false, true, true, true, true, true, true, false, false, false, true, false, true, false, true, false, true, true, false, true]

/-- Each lift is a root modulo q² above the listed distinct simple residue root. -/
theorem lift_data :
    lifted.map (fun r ↦ r % 12622943) = roots ∧ lifted.all (fun r ↦ decide ((r^3-5*r-5) % (12622943^2) = 0)) = true ∧
    roots.all (fun r ↦ decide ((3*r^2-5) % 12622943 ≠ 0)) = true := by decide

theorem valuations :
    (secondGenerators.zipIdx).all (fun pair ↦
      lifted.zipIdx.all (fun x ↦ decide ((pair.1.eval x.1 % 12622943 = 0) ↔ pair.2 = x.2) &&
        decide (pair.1.eval x.1 % (12622943^2) ≠ 0))) = true := by decide

theorem logs :
    (((firstGenerators ++ secondGenerators).flatMap (fun g ↦ lifted.map (localUnit 12622943 g))).map
      (fun u ↦ u^742526)) = expected.map (fun n ↦ (4329198 : ZMod 12622943)^n) ∧
    ((5 : ZMod 12622943)^742526 = 4329198) ∧
    (((1713 + 1814*(1-3124421))^2 : ZMod 12622943)^742526 = (4329198 : ZMod 12622943)^9) ∧
    ((4329198 : ZMod 12622943)^17=1) ∧ ((4329198 : ZMod 12622943) ≠ 1) := by
  have expand (b : ZMod 12622943) : b^742526 = binary 1 b (· * ·) bits := by
    have he := binary_spec (1 : ZMod 12622943) b (· * ·) id rfl (fun _ _ ↦ rfl) bits
    rw [show value bits = 742526 by decide] at he
    exact he.symm
  simp_rw [expand]
  decide

end second

/-- After inserting Z₂=2Z₁, W₂=10Z₁−W₁, the two principal equations at the first
prime give the Frobenius readings (15Z₁+6W₁,2Z₁+W₁). -/
theorem first_frobenius (z w : ZMod 17) :
    -((11-2)*z+(4-2)*w+(7-8)*(2*z)+(16-8)*(10*z-w)) = 15*z+6*w ∧
    -((6-7)*z+(4-7)*w+(6-5)*(2*z)+(3-5)*(10*z-w)) = 2*z+w := by
  have hp : (17 : ZMod 17)=0 := by decide
  constructor
  · linear_combination (-6*z)*hp
  · linear_combination z*hp

def quadratic {R : Type*} [CommRing R] (x y : R) : R := 8*x^2+11*x*y+9*y^2

theorem no_square_six : ∀ t : ZMod 17, t^2 ≠ 6 := by decide

theorem no_prime_field_eigenvalue : ∀ t : ZMod 17, (t-15)*(t-1)-12 ≠ 0 := by decide

theorem determinant_read (i j : ZMod 17) :
    ((9*i+14*j)-15*i)*((9*i+14*j)-i)-12*i^2 = quadratic i j := by
  unfold quadratic
  have hp : (17 : ZMod 17)=0 := by decide
  linear_combination (-4*i^2 + i*j + 11*j^2)*hp

theorem anisotropic : ∀ i j : ZMod 17, quadratic i j = 0 ↔ i = 0 ∧ j = 0 := by decide

/-- The readings Z,W may live in any extension field. The two leading exponents lie in
the prime field, so the same nonzero determinant works there. -/
theorem detector {K : Type*} [Field K] (e : ZMod 17 →+* K) (i j : ZMod 17)
    (active : i ≠ 0 ∨ j ≠ 0) (z w : K)
    (h₁ : e (9*i+14*j)*z = e i*(15*z+6*w)) (h₂ : e (9*i+14*j)*w = e i*(2*z+w)) :
    z = 0 ∧ w = 0 := by
  have unit : e (quadratic i j) ≠ 0 := fun h ↦ active.elim
    (fun hi ↦ hi ((anisotropic i j).1 (e.injective (by simpa using h))).1)
    (fun hj ↦ hj ((anisotropic i j).1 (e.injective (by simpa using h))).2)
  have det : (e (9*i+14*j)-15*e i)*(e (9*i+14*j)-e i)-12*(e i)^2 ≠ 0 := by
    rw [← determinant_read i j] at unit
    simpa only [map_sub,map_mul,map_pow,map_ofNat] using unit
  have hz : ((e (9*i+14*j)-15*e i)*(e (9*i+14*j)-e i)-12*(e i)^2)*z=0 := by
    linear_combination (e (9*i+14*j)-e i)*h₁+6*e i*h₂
  have hw : ((e (9*i+14*j)-15*e i)*(e (9*i+14*j)-e i)-12*(e i)^2)*w=0 := by
    linear_combination 2*e i*h₁+(e (9*i+14*j)-15*e i)*h₂
  exact ⟨(mul_eq_zero.1 hz).resolve_left det,(mul_eq_zero.1 hw).resolve_left det⟩

/-- Over the cubic coefficient residue field the missing square exists. The eigenvalue
argument depends on the exponents lying in the prime subfield. -/
theorem square_six_in_extension {K : Type*} [Field K] [CharP K 17] (ξ : K) (hξ : ξ^2+ξ+1=0) :
    (7*(1+2*ξ))^2=6 := by
  have hp : (17 : K)=0 := (CharP.cast_eq_zero_iff K 17 17).2 dvd_rfl
  linear_combination 196*hξ-9*hp

end New.Selmer.LengthAudit.FrobeniusRows
