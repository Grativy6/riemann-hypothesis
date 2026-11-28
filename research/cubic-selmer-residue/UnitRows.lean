import FrobeniusNumbers

namespace New.Selmer.DatumAudit.CubicNumerals.UnitRows

open Row

/-- Two opposite cyclic readings of the same three residues. The coefficient of the
difference of the two cube roots is an ordinary two-by-two determinant. -/
theorem conjugate_determinant {K : Type*} [CommRing K] (a b c d x y : K) :
    (a+b*x)*(c+d*y) - (a+b*y)*(c+d*x) = (a*d-b*c)*(y-x) := by ring

theorem zero_of_two_readings {K : Type*} [Field K] {a b c d u v : K}
    (det : a*d-b*c ≠ 0) (first : a*u+b*v=0) (second : c*u+d*v=0) : u=0 ∧ v=0 := by
  have hu : (a*d-b*c)*u=0 := by linear_combination d*first - b*second
  have hv : (a*d-b*c)*v=0 := by linear_combination a*second - c*first
  exact ⟨(mul_eq_zero.1 hu).resolve_left det,(mul_eq_zero.1 hv).resolve_left det⟩

/-- The projections (L₀−L₂,L₁−L₂) of the two triples give these nonzero areas. -/
theorem areas :
    (16*12-1*11 : ZMod 17) = 11 ∧ (4*12-1*11 : ZMod 17) = 3 ∧
    (11 : ZMod 17) ≠ 0 ∧ (3 : ZMod 17) ≠ 0 := by decide


/-- In trace coordinates the two explicit unit equations are the graph of an invertible
map between the two local readings. Either pair alone supports only the zero solution. -/
theorem surviving_readings {K : Type*} [Field K] [CharP K 17] (z₁ w₁ z₂ w₂ : K) :
    (16*z₁+w₁+4*z₂+w₂=0 ∧ 11*z₁+12*w₁+11*z₂+12*w₂=0) ↔
      (z₂=2*z₁ ∧ w₂=10*z₁-w₁) := by
  have h17 : (17 : K)=0 := (CharP.cast_eq_zero_iff K 17 17).2 dvd_rfl
  constructor
  · rintro ⟨first,second⟩
    constructor
    · linear_combination 72*first - 6*second - (64*z₁+13*z₂)*h17
    · linear_combination 2*first + 7*second - (7*z₁+5*w₁+5*z₂+5*w₂)*h17
  · rintro ⟨rfl,rfl⟩
    constructor
    · linear_combination (2*z₁)*h17
    · linear_combination (9*z₁)*h17

namespace first

def roots : List (ZMod 2869771) := [67903, 387238, 2414630]
def unitLogs : List ℕ := [16, 1, 0]
def primeLogs : List ℕ := [9, 10, 15]
private def bits := [false, true, false, true, false, true, true, false, true, true, false, false, true, false, false, true, false, true]

theorem three_roots : roots.Nodup ∧ (∀ x ∈ roots, cubic x = 0) := by
  have rows : roots.all (fun x ↦ decide (cubic x = 0)) = true := by decide
  exact ⟨by decide, by simpa only [List.all_eq_true,decide_eq_true_eq] using rows⟩

theorem read_unit_and_prime :
    (roots.map (fun r ↦ (r+1)^168810) = unitLogs.map (fun i ↦ (93203 : ZMod 2869771)^i)) ∧
    (roots.map (fun r ↦ (r+3)^168810) = primeLogs.map (fun i ↦ (93203 : ZMod 2869771)^i)) ∧
    ((2 : ZMod 2869771)^168810 = 93203) ∧ ((93203 : ZMod 2869771)^17=1) ∧ ((93203 : ZMod 2869771)≠1) := by
  have expand (b : ZMod 2869771) : b^168810 = binary 1 b (· * ·) bits := by
    have he := binary_spec (1 : ZMod 2869771) b (· * ·) id rfl (fun _ _ ↦ rfl) bits
    rw [show value bits = 168810 by decide] at he
    exact he.symm
  simp_rw [expand]
  decide

end first

namespace second

def roots : List (ZMod 12622943) := [6468336, 7763401, 11014149]
def unitLogs : List ℕ := [8, 5, 4]
def primeLogs : List ℕ := [9, 10, 15]
private def bits := [false, true, true, true, true, true, true, false, false, false, true, false, true, false, true, false, true, true, false, true]

theorem three_roots : roots.Nodup ∧ (∀ x ∈ roots, cubic x = 0) := by
  have rows : roots.all (fun x ↦ decide (cubic x = 0)) = true := by decide
  exact ⟨by decide, by simpa only [List.all_eq_true,decide_eq_true_eq] using rows⟩

theorem read_unit_and_prime :
    (roots.map (fun r ↦ (r+1)^742526) = unitLogs.map (fun i ↦ (4329198 : ZMod 12622943)^i)) ∧
    (roots.map (fun r ↦ (r+3)^742526) = primeLogs.map (fun i ↦ (4329198 : ZMod 12622943)^i)) ∧
    ((5 : ZMod 12622943)^742526 = 4329198) ∧ ((4329198 : ZMod 12622943)^17=1) ∧ ((4329198 : ZMod 12622943)≠1) := by
  have expand (b : ZMod 12622943) : b^742526 = binary 1 b (· * ·) bits := by
    have he := binary_spec (1 : ZMod 12622943) b (· * ·) id rfl (fun _ _ ↦ rfl) bits
    rw [show value bits = 742526 by decide] at he
    exact he.symm
  simp_rw [expand]
  decide

end second

end New.Selmer.DatumAudit.CubicNumerals.UnitRows
