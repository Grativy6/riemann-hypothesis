import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace New.Selmer.ArtinReadings

/-- The first principal-unit digit adds when two principal units are multiplied. -/
theorem product_digit (a b : ℤ) :
    (1+17*a)*(1+17*b)-(1+17*(a+b))=289*(a*b) := by ring

/-- Adding 17 is invisible in the first residue, but is visible to the first
Fermat-quotient character. The next principal unit escapes both of these tests. -/
theorem finite_controls :
    (18 : ZMod 17)=1 ∧ (18 : ZMod 289)^16=273 ∧ (273-1)/17=16 ∧
    (290 : ZMod 289)=1 ∧ (290 : ZMod 4913)≠1 ∧
    (-1 : ZMod 3)≠1 ∧ (-1 : ZMod 2)=1 := by decide

/-- Any fixed number of base-17 unit digits can agree for distinct integers. -/
theorem next_digit (n : ℕ) :
    (1+17^(n+1):ℕ)≠1 ∧ 17^(n+1) ∣ ((1+17^(n+1):ℕ)-1) ∧
      ¬17^(n+2) ∣ ((1+17^(n+1):ℕ)-1) := by
  have pos : 0 < 17^(n+1) := by positivity
  have no : ¬(17:ℕ)^(n+2) ∣ 17^(n+1) := by
    intro h
    have le := Nat.le_of_dvd pos h
    rw [show n+2=n+1+1 by omega,pow_succ] at le
    omega
  simpa using (show (1+17^(n+1):ℕ)≠1 ∧ (17:ℕ)^(n+1) ∣ 17^(n+1) ∧ ¬(17:ℕ)^(n+2) ∣ 17^(n+1)
    from ⟨by omega,dvd_refl _,no⟩)

/-- Squaring has inverse squaring on cube roots. On a group of order two it loses
the nonidentity element, so the same construction cannot read that sign. -/
theorem odd_even_boundary :
    (∀ x : ZMod 3, 2*(2*x)=x) ∧ (2*(1:ZMod 2)=0 ∧ (1:ZMod 2)≠0) := by decide

end New.Selmer.ArtinReadings
