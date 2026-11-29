import CrossReadings
import FiveExplicitTests

namespace New.Selmer.ClassTransfer.Sextic.Ray

open Function
open New.Selmer.LengthAudit.CrossReadings

inductive Site | first | second
  deriving DecidableEq, Fintype

namespace Site

def q : Site → ℕ | first => 2869771 | second => 12622943
def cofactor : Site → ℕ | first => 9930 | second => 43678
def generator : Site → ℕ | first => 2 | second => 5
def rootOfUnity : Site → ℕ | first => 1342354 | second => 7739729
def omegaValue : Site → ℕ | first => 261465 | second => 3124421

instance (s : Site) : Fact s.q.Prime := ⟨by
  cases s
  · exact atFirst.prime
  · exact atSecond.prime⟩

def roots (s : Site) : Fin 3 → ZMod s.q := match s with
  | first => ![67903,387238,2414630]
  | second => ![6468336,7763401,11014149]

def firstRow (s : Site) : Fin 3 → ℕ := match s with
  | first => ![237,18,34]
  | second => ![59,192,38]

def secondRow (s : Site) : Fin 3 → ℕ := match s with
  | first => ![264,231,83]
  | second => ![162,214,202]

theorem cofactor_spec (s : Site) : s.cofactor * 289 = s.q - 1 := by cases s <;> decide

theorem roots_simple (s : Site) (j : Fin 3) :
    s.roots j ^ 3 - 5 * s.roots j - 5 = 0 ∧ 3 * s.roots j ^ 2 - 5 ≠ 0 := by
  cases s <;> fin_cases j <;> decide

theorem roots_injective (s : Site) : Injective s.roots := by cases s <;> decide

/-- With the pictured root order the alternating product has the same sign
relative to the specified square root of minus seven at both base primes. -/
theorem orientation (s : Site) :
    (s.roots 0 - s.roots 1) * (s.roots 0 - s.roots 2) * (s.roots 1 - s.roots 2) =
      -5 * (2 * (s.omegaValue : ZMod s.q) - 1) := by cases s <;> decide

theorem root_power (s : Site) : (s.rootOfUnity : ZMod s.q)^289=1 ∧
    (s.rootOfUnity : ZMod s.q)^17≠1 := by
  cases s
  · exact ⟨atFirst.logarithms.2.2.2.1,atFirst.logarithms.2.2.2.2.1⟩
  · exact ⟨atSecond.logarithms.2.2.2.1,atSecond.logarithms.2.2.2.2.1⟩

theorem residue_of_generator (s : Site) :
    (s.generator : ZMod s.q) ^ s.cofactor = s.rootOfUnity := by
  cases s
  · exact atFirst.logarithms.1
  · exact atSecond.logarithms.1

theorem first_powers (s : Site) (i : Fin 3) :
    (s.roots i+1)^s.cofactor = (s.rootOfUnity : ZMod s.q) ^ (s.firstRow i) := by
  cases s
  · have h := congrArg (fun a : List (ZMod 2869771) ↦ a[i.val]!) atFirst.logarithms.2.2.2.2.2.1
    fin_cases i <;> exact h
  · have h := congrArg (fun a : List (ZMod 12622943) ↦ a[i.val]!) atSecond.logarithms.2.2.2.2.2.1
    fin_cases i <;> exact h

theorem second_powers (s : Site) (i : Fin 3) :
    (s.roots i+3)^s.cofactor = (s.rootOfUnity : ZMod s.q) ^ (s.secondRow i) := by
  cases s
  · have h := congrArg (fun a : List (ZMod 2869771) ↦ a[i.val]!) atFirst.logarithms.2.2.2.2.2.2
    fin_cases i <;> exact h
  · have h := congrArg (fun a : List (ZMod 12622943) ↦ a[i.val]!) atSecond.logarithms.2.2.2.2.2.2
    fin_cases i <;> exact h

end Site
end New.Selmer.ClassTransfer.Sextic.Ray
