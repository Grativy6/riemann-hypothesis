import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace New.Selmer.LengthAudit.CrossReadings


/-- Least significant bit first, so a short trace suffices even at the larger prime norm. -/
def value : List Bool → ℕ
  | [] => 0
  | b :: tail => value tail * 2 + if b then 1 else 0

def binary {A : Type*} (one x : A) (mul : A → A → A) : List Bool → A
  | [] => one
  | b :: tail =>
    let u := binary one x mul tail
    if b then mul (mul u u) x else mul u u

theorem binary_spec {A K : Type*} [Monoid K] (one x : A) (mul : A → A → A) (f : A → K)
    (h1 : f one = 1) (hm : ∀ r s, f (mul r s) = f r * f s) (bs : List Bool) :
    f (binary one x mul bs) = f x ^ value bs := by
  induction bs with
  | nil => simp [binary,value,h1]
  | cons b t ih => cases b <;> simp [binary,value,hm,ih,pow_add,pow_mul,sq]


namespace atFirst

theorem prime : Nat.Prime 2869771 := by norm_num
private def bits := [false, true, false, true, false, false, true, true, false, true, true, false, false, true]

theorem residue_arithmetic :
    (1713 + 1814*261465 : ZMod 2869771) = 787008 ∧
    (1713 + 1814*(1-261465) : ZMod 2869771) = 2088003 ∧
    (787008 : ZMod 2869771) ≠ 0 ∧ (787008 : ZMod 2869771)*1250025 = 2088003 := by decide

def roots : List (ZMod 2869771) := [67903, 387238, 2414630]
def unitLogs : List ℕ := [237, 18, 34]
def primeLogs : List ℕ := [264, 231, 83]

/-- Project residues to the subgroup of order 289 by the exponent (q−1)/289. The cross
reading is the logarithm of the conjugate prime generator divided by the prime generator. -/
theorem logarithms :
    ((2 : ZMod 2869771)^9930 = 1342354) ∧ ((1250025 : ZMod 2869771)^9930 = 777945) ∧
    ((1342354 : ZMod 2869771)^108 = 777945) ∧ ((1342354 : ZMod 2869771)^289 = 1) ∧ ((1342354 : ZMod 2869771)^17 ≠ 1) ∧
    (roots.map (fun x ↦ (x+1)^9930) = unitLogs.map (fun i ↦ (1342354 : ZMod 2869771)^i)) ∧
    (roots.map (fun x ↦ (x+3)^9930) = primeLogs.map (fun i ↦ (1342354 : ZMod 2869771)^i)) := by
  have expand (b : ZMod 2869771) : b^9930 = binary 1 b (· * ·) bits := by
    have he := binary_spec (1 : ZMod 2869771) b (· * ·) id rfl (fun _ _ ↦ rfl) bits
    rw [show value bits = 9930 by decide] at he
    exact he.symm
  simp_rw [expand]
  decide

end atFirst

namespace atSecond

theorem prime : Nat.Prime 12622943 := by norm_num
private def bits := [false, true, true, true, true, false, false, true, false, true, false, true, false, true, false, true]

theorem residue_arithmetic :
    (1361 + 450*3124421 : ZMod 12622943) = 4844138 ∧
    (1361 + 450*(1-3124421) : ZMod 12622943) = 7781977 ∧
    (4844138 : ZMod 12622943) ≠ 0 ∧ (4844138 : ZMod 12622943)*1409903 = 7781977 := by decide

def roots : List (ZMod 12622943) := [6468336, 7763401, 11014149]
def unitLogs : List ℕ := [59, 192, 38]
def primeLogs : List ℕ := [162, 214, 202]

/-- Project residues to the subgroup of order 289 by the exponent (q−1)/289. The cross
reading is the logarithm of the conjugate prime generator divided by the prime generator. -/
theorem logarithms :
    ((5 : ZMod 12622943)^43678 = 7739729) ∧ ((1409903 : ZMod 12622943)^43678 = 4973031) ∧
    ((7739729 : ZMod 12622943)^235 = 4973031) ∧ ((7739729 : ZMod 12622943)^289 = 1) ∧ ((7739729 : ZMod 12622943)^17 ≠ 1) ∧
    (roots.map (fun x ↦ (x+1)^43678) = unitLogs.map (fun i ↦ (7739729 : ZMod 12622943)^i)) ∧
    (roots.map (fun x ↦ (x+3)^43678) = primeLogs.map (fun i ↦ (7739729 : ZMod 12622943)^i)) := by
  have expand (b : ZMod 12622943) : b^43678 = binary 1 b (· * ·) bits := by
    have he := binary_spec (1 : ZMod 12622943) b (· * ·) id rfl (fun _ _ ↦ rfl) bits
    rw [show value bits = 43678 by decide] at he
    exact he.symm
  simp_rw [expand]
  decide

end atSecond

theorem cross_exponents : 235 % 17 = 14 ∧ 108 % 17 = 6 ∧ Nat.Coprime 235 289 ∧ Nat.Coprime 108 289 := by decide

/-- The two ordinary 17-unit equations at full modulus 289. Their solution reduces modulo
17 to Z₂=2Z₁, W₂=10Z₁−W₁. The conclusion works over every ring killed by 289. -/
theorem full_unit_equations {B : Type*} [CommRing B] (h : (289 : B)=0) (z w v t : B) :
    (203*z+273*w+21*v+154*t=0 ∧ 181*z+148*w+249*v+12*t=0) ↔
    (v=257*z+51*w ∧ t=95*z+254*w) := by
  constructor
  · rintro ⟨first,second⟩
    constructor
    · linear_combination 225*first + 147*second - (251*z + 288*w + 143*v + 126*t)*h
    · linear_combination 172*first + 177*second - (232*z + 254*w + 165*v + 99*t)*h
  · rintro ⟨rfl,rfl⟩
    constructor
    · linear_combination (70*z + 140*w)*h
    · linear_combination (226*z + 55*w)*h

end New.Selmer.LengthAudit.CrossReadings
