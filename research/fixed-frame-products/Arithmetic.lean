import FrameFiber
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

namespace Hearthline.FrameFiber

/-- Over the Gaussian integers the sideways step is (1+i)q and the imaginary part of a is free. -/
theorem gaussian_trace_iff (a b : GaussianInt) :
    a + star a = star b * b ↔ ∃ (q : GaussianInt) (t : ℤ),
      b = (⟨1, 1⟩ : GaussianInt) * q ∧ a = ⟨q.re ^ 2 + q.im ^ 2, t⟩ := by
  constructor
  · intro h
    have re := congrArg Zsqrtd.re h
    simp at re
    have hs (z : ℤ) : (z * z) % 2 = z % 2 := by
      rw [Int.mul_emod]
      rcases Int.emod_two_eq_zero_or_one z with hz | hz <;> simp [hz]
    have even_sum : (b.re * b.re + b.im * b.im) % 2 = 0 := by
      have hsum : b.re * b.re + b.im * b.im = 2 * a.re := by linear_combination -re
      rw [hsum]
      omega
    rw [Int.add_emod, hs, hs] at even_sum
    let x := (b.re + b.im) / 2
    let y := (b.im - b.re) / 2
    have hx : 2 * x = b.re + b.im := by dsimp [x]; omega
    have hy : 2 * y = b.im - b.re := by dsimp [y]; omega
    have hb₁ : b.re = x - y := by omega
    have hb₂ : b.im = x + y := by omega
    refine ⟨⟨x, y⟩, a.im, ?_, Zsqrtd.ext ?_ rfl⟩
    · apply Zsqrtd.ext
      · change b.re = 1 * x + -1 * 1 * y
        omega
      · change b.im = 1 * y + 1 * x
        omega
    · change a.re = x ^ 2 + y ^ 2
      rw [hb₁, hb₂] at re
      nlinarith
  · rintro ⟨q, t, rfl, rfl⟩
    apply Zsqrtd.ext <;> simp <;> ring

/-- Which residues of a coefficient make the weighted squared length vanish for this family?
Taking k=1 detects every failure. -/
theorem length_modulus_iff (m : ℕ) (u : ZMod m) :
    (∀ k : ZMod m, 8 * k ^ 2 * u ^ 2 = 0) ↔ 8 * u ^ 2 = 0 := by
  constructor
  · intro h; simpa using h 1
  · intro h k
    calc
      8 * k ^ 2 * u ^ 2 = k ^ 2 * (8 * u ^ 2) := by ring
      _ = 0 := by rw [h, mul_zero]

example : ∀ u : ZMod 10, 8 * u ^ 2 = 0 ↔ u = 0 ∨ u = 5 := by decide

end Hearthline.FrameFiber
