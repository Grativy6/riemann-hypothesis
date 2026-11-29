import PrincipalElements
import UnitTransport

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open New.Selmer.LengthAudit.FrobeniusRows New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

private theorem unit_of_res (t : Site) {x : ℤ_[t.q]} (h : PadicInt.toZMod x ≠ 0) : IsUnit x := by
  by_contra bad
  apply h
  apply RingHom.mem_ker.mp
  rw [PadicInt.ker_toZMod,IsLocalRing.mem_maximalIdeal,mem_nonunits_iff]
  exact bad

/-- The computed lift and the actual p-adic root agree modulo the prime squared.
Their difference times a unit is their difference in cubic values. -/
theorem actual_second_digit (t : Site) (j : Fin 3) :
    (t.q : ℤ_[t.q])^2 ∣ t.liftInt j - (liftAt t j : ℤ_[t.q]) := by
  let z := t.liftInt j
  let a : ℤ_[t.q] := liftAt t j
  have rz : PadicInt.toZMod z=t.roots j := t.reduction_lift j
  have ra : PadicInt.toZMod a=t.roots j := by simpa [a] using lift_reduces t j
  let c := z^2+z*a+a^2-5
  have unit : IsUnit c := unit_of_res t (by
    change PadicInt.toZMod (z^2+z*a+a^2-5)≠0
    rw [map_sub,map_add,map_add,map_pow,map_pow,map_mul,map_ofNat,rz,ra]
    convert (t.roots_simple j).2 using 1; ring)
  have fz : z^3-5*z-5=0 := (t.lifted_root j).choose_spec.1
  obtain ⟨n,hn⟩ := lift_mod_square t j
  have fa : a^3-5*a-5 = (t.q:ℤ_[t.q])^2*(n:ℤ_[t.q]) := by
    dsimp [a]
    exact_mod_cast hn
  have div : (t.q:ℤ_[t.q])^2 ∣ (z-a)*c := ⟨-n, by
    dsimp [c]; linear_combination fz-fa⟩
  exact unit.dvd_mul_right.mp div

private theorem eval_difference (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) :
    ∃ n : ℤ_[t.q], evaluate (coefficient s i) (t.liftInt j) =
      ((coefficient s i).eval (liftAt t j) : ℤ_[t.q]) + (t.q:ℤ_[t.q])^2*n := by
  obtain ⟨c,hc⟩ := actual_second_digit t j
  let g := coefficient s i
  refine ⟨c*((g.b:ℤ_[t.q])+(g.c:ℤ_[t.q])*(t.liftInt j+(liftAt t j:ℤ_[t.q]))), ?_⟩
  change evaluate g _ = ((g.eval _ : ℤ) : ℤ_[t.q]) + _
  simp only [evaluate,Generator.eval,Int.cast_add,Int.cast_mul,Int.cast_pow]
  linear_combination ((g.b:ℤ_[t.q])+(g.c:ℤ_[t.q])*(t.liftInt j+(liftAt t j:ℤ_[t.q])))*hc

def factor (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) : ℕ := if s=t ∧ i=j then t.q else 1

theorem factor_nonzero (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) : factor s i t j ≠ 0 := by
  unfold factor
  split_ifs <;> simp [(Fact.out : Nat.Prime t.q).ne_zero]

/-- Evaluation of the actual root splits into the marked rational prime and a
local unit with exactly the tabulated residue. At all other positions the factor is one. -/
theorem local_factor (s : Site) (i : Fin 3) (t : Site) (j : Fin 3) :
    ∃ u : ℤ_[t.q]ˣ, evaluate (coefficient s i) (t.liftInt j) =
      (factor s i t j : ℤ_[t.q])*u.val ∧ PadicInt.toZMod u.val=localUnitValue s i t j := by
  let y := (coefficient s i).eval (liftAt t j)
  obtain ⟨n,hn⟩ := eval_difference s i t j
  change evaluate _ _ = (y:ℤ_[t.q]) + _ at hn
  have p : PadicInt.toZMod (t.q:ℤ_[t.q])=0 := by rw [map_natCast,ZMod.natCast_self]
  by_cases marked : s=t ∧ i=j
  · have zero : y % (t.q:ℤ)=0 := (marking s i t j).1.2 marked
    let d := y/(t.q:ℤ)
    have divided : d*(t.q:ℤ)=y := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero zero)
    have casted : (d:ℤ_[t.q])*(t.q:ℤ_[t.q])=(y:ℤ_[t.q]) := by exact_mod_cast divided
    let a : ℤ_[t.q] := d + (t.q:ℤ_[t.q])*n
    have res : PadicInt.toZMod a=localUnitValue s i t j := by
      change PadicInt.toZMod ((d:ℤ_[t.q])+(t.q:ℤ_[t.q])*n) =
        (if y % (t.q:ℤ)=0 then (d:ZMod t.q) else (y:ZMod t.q))
      simp [zero,p]
    let u := (unit_of_res t (res ▸ local_nonzero s i t j)).unit
    refine ⟨u,?_,res⟩
    change evaluate _ _ = _ * a
    have which : factor s i t j=t.q := by unfold factor; split <;> simp_all
    rw [which,hn,←casted]
    dsimp [a]
    ring
  · have nz : y % (t.q:ℤ) ≠ 0 := fun h ↦ marked ((marking s i t j).1.1 h)
    let a := evaluate (coefficient s i) (t.liftInt j)
    have res : PadicInt.toZMod a=localUnitValue s i t j := by
      change PadicInt.toZMod (evaluate _ _) =
        (if y % (t.q:ℤ)=0 then ((y/(t.q:ℤ):ℤ):ZMod t.q) else (y:ZMod t.q))
      rw [hn,map_add,map_mul,map_pow,p]
      simp [nz]
    let u := (unit_of_res t (res ▸ local_nonzero s i t j)).unit
    exact ⟨u,by change a=_*a; simp [factor,marked],res⟩

/-- The local log of the denominator-cleared principal value is the recorded
residue logarithm modulo 289, at both primes and at all six root assignments. -/
theorem local_reading (s : Site) (i : Fin 3) (t : Site) (b : Bool) (j : Fin 3)
    (x : ℚ_[t.q]ˣ) (hx : x.val = t.embedding (assignment b j) (alpha s i).val / (factor s i t j : ℚ_[t.q])) :
    (t.localLog x).toAdd=(digits s t i j : ZMod 289) := by
  obtain ⟨u,eq,res⟩ := local_factor s i t j
  have val : x.val=(u.val:ℚ_[t.q]) := by
    rw [hx,alpha_at,eq,PadicInt.coe_mul,PadicInt.coe_natCast]
    exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (factor_nonzero s i t j))
  apply t.local_log_unit x u.val val (res ▸ local_nonzero s i t j)
  rw [res]
  exact digit_power s i t j

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
