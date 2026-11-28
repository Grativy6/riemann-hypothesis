import New.Congruences.Selmer.Line
import Mathlib.Algebra.CharP.Lemmas

noncomputable section

namespace New.Selmer.DatumAudit

open Finset MvPolynomial Matrix.Module
open scoped Classical

section Associativity
variable {A G V : Type*} [CommRing A] [Group G] [AddCommGroup V] [Module A V]
  (R : G →* Module.End A V) (w : G → A) {z : G → V}

/-- Expanding the same cocycle on the two bracketings of a triple shows that each scalar
multiplication defect annihilates every value. Invertibility of the underlying action lets us
remove the matrix from the final factor. -/
theorem associator_annihilates (hz : ∀ g h, z (g*h) = z g + w g • R g (z h)) (g h k : G) : (w (g*h) - w g * w h) • z k = 0 := by
  have assoc := congrArg z (mul_assoc g h k)
  rw [hz (g*h) k, hz g (h*k), hz g h, hz h k] at assoc
  simp only [map_mul, mul_apply_eq_comp, map_add, map_smul, smul_add, smul_smul, add_assoc,
    add_right_inj] at assoc
  have transported : (w (g*h) - w g * w h) • R (g*h) (z k) = 0 := by
    rw [sub_smul, map_mul, mul_apply_eq_comp]
    exact sub_eq_zero.2 assoc
  have undo := congrArg (R ((g*h)⁻¹)) transported
  simpa only [map_smul, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
    one_apply_eq_self, map_zero] using undo

end Associativity

section Coordinates
variable {G O R σ n B : Type} [Group G] [CommRing O] [CommRing R] [Fintype σ] [Fintype n]
  [DecidableEq n] [AddCommGroup B] [Module R B] {q : ℕ}
  (lam : σ → G →* Multiplicative (ZMod q)) (x : σ → R) (e : O →+* R) (ρ : G →* Matrix n n O)

/-- An element singled out by one coordinate gives all its cyclic powers on the weight. -/
theorem weight_at_basis_power (i : σ) {g : G} (hg : ∀ j, (lam j g).toAdd = if j = i then 1 else 0)
    (m : ℕ) : eval x (universalChar lam (g^m)) = (1 + x i) ^ (m % q) := by
  classical
  rw [eval_universalChar, Fintype.prod_eq_single i fun j hj ↦ ?_]
  · simp [map_pow, toAdd_pow, hg, nsmul_eq_mul, ZMod.val_natCast]
  · simp [map_pow, toAdd_pow, hg, hj]

/-- For independent cyclic coordinates of modulus greater than one, the exact root equation
at every single coordinate annihilates the cocycle, including points that are not characters. -/
theorem root_defect_annihilates (hq : 1 < q) (i : σ) {g : G}
    (hg : ∀ j, (lam j g).toAdd = if j = i then 1 else 0) {c : G → n → B}
    (hc : ∀ s t, c (s*t) = c s + pointTwist lam x e ρ s • c t) (t : G) :
    ((1 + x i)^q - 1) • c t = 0 := by
  let act := actionRep R (n → B) (e.mapMatrix.toMonoidHom.comp ρ)
  let weight (s : G) := eval x (universalChar lam s)
  have coc (s v : G) : c (s*v) = c s + weight s • act s (c v) := by
    rw [hc s v]
    change c s + (weight s • (ρ s).map e) • c v = c s + weight s • ((ρ s).map e • c v)
    rw [smul_assoc]
  have row := associator_annihilates act weight coc (g ^ (q-1)) g t
  have last : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
  have w1 : weight g = 1+x i := by
    simpa [weight, Nat.mod_eq_of_lt hq] using weight_at_basis_power lam x i hg 1
  have low : q-1 < q := by omega
  have wprev : weight (g^(q-1)) = (1+x i)^(q-1) := by
    simpa [weight, Nat.mod_eq_of_lt low] using weight_at_basis_power lam x i hg (q-1)
  have wq : weight (g^q) = 1 := by simpa [weight] using weight_at_basis_power lam x i hg q
  rw [← pow_succ, last, wq, wprev, w1, ← pow_succ, last] at row
  calc ((1 + x i)^q - 1) • c t = -((1 - (1 + x i)^q) • c t) := by rw [← neg_smul, neg_sub]
       _ = 0 := by rw [row, neg_zero]

end Coordinates
end New.Selmer.DatumAudit
