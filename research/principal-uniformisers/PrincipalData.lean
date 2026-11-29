import QuadraticOrientation
import FrobeniusRows

namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open New.Selmer.LengthAudit New.Selmer.LengthAudit.FrobeniusRows
open Function

def triples : Site → List Generator | .first => firstGenerators | .second => secondGenerators

def coefficient (s : Site) (i : Fin 3) : Generator :=
  (triples s)[i.val]'(by cases s <;> exact i.isLt)

def liftList : Site → List ℤ | .first => first.lifted | .second => second.lifted

def liftAt (s : Site) (i : Fin 3) : ℤ :=
  (liftList s)[i.val]'(by cases s <;> exact i.isLt)

def sign (s : Site) : Fin 3 → ℤ := match s with
  | .first => ![1,-1,-1]
  | .second => ![1,1,-1]

theorem signed_norm (s : Site) (i : Fin 3) :
    sign s i * (coefficient s i).norm = (s.q : ℤ) := by
  cases s <;> fin_cases i <;> decide

theorem lift_reduces (t : Site) (j : Fin 3) :
    ((liftAt t j : ℤ) : ZMod t.q) = t.roots j := by cases t <;> fin_cases j <;> decide

theorem lift_mod_square (t : Site) (j : Fin 3) :
    (t.q:ℤ)^2 ∣ (liftAt t j)^3-5*liftAt t j-5 := by cases t <;> fin_cases j <;> decide

/-- Exactly one root index at the generator's own rational prime is marked. -/
theorem marking (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) :
    ((coefficient s i).eval (liftAt t j) % (t.q:ℤ) = 0 ↔ s=t ∧ i=j) ∧
    (coefficient s i).eval (liftAt t j) % ((t.q:ℤ)^2) ≠ 0 := by
  cases s <;> cases t <;> fin_cases i <;> fin_cases j <;> decide

def localUnitValue (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) : ZMod t.q :=
  localUnit t.q (coefficient s i) (liftAt t j)

theorem local_nonzero (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) :
    localUnitValue s i t j ≠ 0 := by cases s <;> cases t <;> fin_cases i <;> fin_cases j <;> decide

/-- Rows are indexed by the principal element, columns by its local root index. -/
def digits (s t : Site) : Fin 3 → Fin 3 → ℕ := match s,t with
  | .first,.first => ![![96,157,36],![6,140,143],![239,263,76]]
  | .first,.second => ![![143,186,42],![23,207,141],![146,75,150]]
  | .second,.first => ![![8,234,38],![78,126,76],![90,245,234]]
  | .second,.second => ![![116,194,268],![118,44,127],![173,146,259]]

private def bits : Site → List Bool
  | .first => [false,true,false,true,false,false,true,true,false,true,true,false,false,true]
  | .second => [false,true,true,true,true,false,false,true,false,true,false,true,false,true,false,true]

private theorem binary_pow (t : Site) (a : ZMod t.q) :
    a^t.cofactor = CrossReadings.binary 1 a (·*·) (bits t) := by
  have eq := CrossReadings.binary_spec (1:ZMod t.q) a (·*·) id rfl (fun _ _ ↦ rfl) (bits t)
  rw [show CrossReadings.value (bits t)=t.cofactor by cases t <;> decide] at eq
  exact eq.symm

/-- The exponent is measured on exactly the prescribed order-289 residue generator. -/
theorem digit_power (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) :
    (localUnitValue s i t j)^t.cofactor = (t.rootOfUnity:ZMod t.q)^(digits s t i j) := by
  rw [binary_pow]
  cases s <;> cases t <;> fin_cases i <;> fin_cases j <;> decide

def matrixRow (s : Site) : Fin 3 → (ℕ×ℕ) := match s with
  | .first => ![(185,57),(206,239),(187,282)]
  | .second => ![(173,53),(81,105),(35,131)]


/-- Discarding the second root digit changes the first unit log from 96 to 43,
even though both unnormalised values vanish modulo the first prime. -/
theorem first_digit_control :
    localUnit 2869771 (coefficient .first 0) 67903 = 41773 ∧
    localUnitValue .first 0 .first 0 = 1228121 ∧
    (41773 : ZMod 2869771)^9930 = 1342354^43 ∧
    (1228121 : ZMod 2869771)^9930 = 1342354^96 ∧
    (43 : ZMod 17) ≠ 96 := by
  have short : (41773 : ZMod Site.first.q) ^ Site.first.cofactor =
      (Site.first.rootOfUnity : ZMod Site.first.q)^43 := by
    rw [binary_pow]
    decide
  have full := digit_power Site.first 0 Site.first 0
  rw [show localUnitValue .first 0 .first 0 = 1228121 by decide] at full
  exact ⟨by decide, by decide, short, full, by decide⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
