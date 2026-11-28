import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace New.Selmer.DatumAudit.CubicNumerals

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

structure Row (A : Type*) where
  c : A
  b : A
  a : A
deriving DecidableEq

namespace Row

def multiply {A : Type*} [CommRing A] (u v : Row A) : Row A :=
  let third := u.b*v.a + u.a*v.b
  let fourth := u.a*v.a
  ⟨u.c*v.c + 5*third, u.c*v.b + u.b*v.c + 5*third + 5*fourth, u.c*v.a + u.b*v.b + u.a*v.c + 5*fourth⟩

def evaluate {A K : Type*} [CommRing A] [CommRing K] (e : A →+* K) (x : K) (t : Row A) : K :=
  e t.c + e t.b * x + e t.a * x^2

def cubic {K : Type*} [CommRing K] (x : K) : K := x^3-5*x-5

theorem product {A K : Type*} [CommRing A] [CommRing K] (e : A →+* K) {x : K} (hx : cubic x = 0)
    (u v : Row A) : evaluate e x (multiply u v) = evaluate e x u * evaluate e x v := by
  simp only [evaluate,multiply,map_add,map_mul,map_ofNat]
  unfold cubic at hx
  linear_combination -(e u.b * e v.a + e u.a * e v.b + e u.a * e v.a * x) * hx

def powerX (A : Type*) [CommRing A] (bits : List Bool) : Row A :=
  binary ⟨1,0,0⟩ ⟨0,1,0⟩ multiply bits

theorem powerX_spec {A K : Type*} [CommRing A] [CommRing K] (e : A →+* K) {x : K} (hx : cubic x = 0)
    (bits : List Bool) : evaluate e x (powerX A bits) = x ^ value bits := by
  simpa [powerX,evaluate] using
    binary_spec (⟨1,0,0⟩ : Row A) ⟨0,1,0⟩ multiply (evaluate e x) (by simp [evaluate]) (product e hx) bits

def advance {A : Type*} [CommRing A] (u : Row A) (b : Bool) : Row A :=
  if b then multiply (multiply u u) ⟨0,1,0⟩ else multiply u u

def traceOK {A : Type*} [CommRing A] [DecidableEq A] (u : Row A) : List (Bool × Row A) → Bool
  | [] => true
  | (b,v)::tail => decide (advance u b = v) && traceOK v tail

def traceExponent {A : Type*} (n : ℕ) : List (Bool × Row A) → ℕ
  | [] => n
  | (b,_)::tail => traceExponent (2*n + if b then 1 else 0) tail

def traceEnd {A : Type*} (u : Row A) : List (Bool × Row A) → Row A
  | [] => u
  | (_,v)::tail => traceEnd v tail

/-- Each supplied intermediate row is checked before it is used by the next squaring. -/
theorem trace_sound {A K : Type*} [CommRing A] [DecidableEq A] [CommRing K]
    (e : A →+* K) {x : K} (hx : cubic x = 0) (trace : List (Bool × Row A)) (u : Row A) (n : ℕ)
    (hu : x^n = evaluate e x u) (ok : traceOK u trace = true) :
    x^(traceExponent n trace) = evaluate e x (traceEnd u trace) := by
  induction trace generalizing u n with
  | nil => exact hu
  | cons step rest ih =>
    obtain ⟨b,v⟩ := step
    obtain ⟨hit, tail⟩ := (Bool.and_eq_true_iff.1 ok)
    have he : advance u b = v := of_decide_eq_true hit
    apply ih _ _ _ tail
    rw [← he]
    have hX : evaluate e x (⟨0,1,0⟩ : Row A) = x := by simp [evaluate]
    cases b <;> simp [advance,product e hx,hX,← hu,pow_add,two_mul]

end Row

theorem norm_bound_integer_check : (64*5*175 : ℕ)^2*7 < (17*27*324)^2 := by decide

theorem minkowski_estimate : (4 / Real.pi)^3 * (720 / 46656) * Real.sqrt 214375 < 17 := by
  have ratio : (4 : ℝ) / Real.pi < 4 / 3 := (div_lt_div_iff₀ Real.pi_pos (by norm_num)).2 (by nlinarith [Real.pi_gt_three])
  have root := Real.sq_sqrt (by norm_num : 0 ≤ (214375 : ℝ))
  have cut : Real.sqrt 214375 < 464 := by nlinarith [Real.sqrt_nonneg (214375 : ℝ)]
  calc (4 / Real.pi)^3 * (720 / 46656) * Real.sqrt 214375
      ≤ (4 / 3 : ℝ)^3 * (720 / 46656) * Real.sqrt 214375 := by gcongr
    _ < (4 / 3 : ℝ)^3 * (720 / 46656) * 464 := by gcongr
    _ < 17 := by norm_num

end New.Selmer.DatumAudit.CubicNumerals
