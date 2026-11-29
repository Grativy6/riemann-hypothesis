import PairCharacters

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray

open New.Selmer.CriticalDepth.Seven NumberField
open scoped Classical

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

def root (i : Fin 3) : F := (numberRoots.symm i).val
def alternating {B : Type*} [CommRing B] (v : Fin 3 → B) := (v 0-v 1)*(v 0-v 2)*(v 1-v 2)
def delta : F := alternating root

private theorem different {i j : Fin 3} (h : i≠j) : root i ≠ root j :=
  fun eq ↦ h (numberRoots.symm.injective (Subtype.ext eq))

private theorem pair_sum {i j : Fin 3} (ne : i≠j) :
    root i^2 + root i * root j + root j^2 - 5 = 0 := by
  have ri : root i^3-5*root i-5=0 := root_equation (numberRoots.symm i)
  have rj : root j^3-5*root j-5=0 := root_equation (numberRoots.symm j)
  have eq : (root i-root j)*(root i^2+root i*root j+root j^2-5)=0 := by
    linear_combination ri-rj
  exact (mul_eq_zero.1 eq).resolve_left (sub_ne_zero.2 (different ne))

theorem delta_square : delta^2 = -175 := by
  let x := root 0
  let y := root 1
  let z := root 2
  have xy : x^2+x*y+y^2-5=0 := pair_sum (by decide : (0:Fin 3)≠1)
  have xz : x^2+x*z+z^2-5=0 := pair_sum (by decide : (0:Fin 3)≠2)
  have fac : (y-z)*(x+y+z)=0 := by linear_combination xy-xz
  have sum := (mul_eq_zero.1 fac).resolve_left (sub_ne_zero.2 (different (by decide : (1:Fin 3)≠2)))
  have pair : x*y+x*z+y*z = -5 := by linear_combination (x+y)*sum-xy
  have rx : x^3-5*x-5=0 := root_equation (numberRoots.symm 0)
  have prod : x*y*z=5 := by linear_combination (x*y)*sum-x*xy+rx
  change ((x-y)*(x-z)*(y-z))^2 = _
  calc _ = (x+y+z)^2*(x*y+x*z+y*z)^2-4*(x*y+x*z+y*z)^3-
             4*(x+y+z)^3*(x*y*z)-27*(x*y*z)^2+18*(x+y+z)*(x*y+x*z+y*z)*(x*y*z) := by ring
       _ = _ := by rw [sum,pair,prod];norm_num

/-- The orientation of the enumeration fixes a single choice of the rational
quadratic square root throughout the two-prime calculation. -/
theorem one_global_sign :
    delta = 5*algebraMap E F (QuadField.sqrtNegD 7) ∨ delta = -(5*algebraMap E F (QuadField.sqrtNegD 7)) := by
  let r := algebraMap E F (QuadField.sqrtNegD 7)
  have sq : r^2 = -7 := by
    change (algebraMap E F _)^2 = _
    rw [←map_pow,QuadField.sqrtNegD_sq,map_neg,map_natCast]
    rfl
  have product : (delta-5*r)*(delta+5*r)=0 := by linear_combination delta_square-25*sq
  exact (mul_eq_zero.1 product).imp sub_eq_zero.1 eq_neg_of_add_eq_zero_left

def liftedDelta (s : Site) (b : Bool) (j : Fin 3) : ℤ_[s.q] :=
  alternating (fun i ↦ s.liftInt (indexAt b j i))

theorem delta_under_embedding (s : Site) (b : Bool) (j : Fin 3) :
    s.embedding (assignment b j) delta = (liftedDelta s b j : ℚ_[s.q]) := by
  simp only [delta,alternating,root,map_mul,map_sub,Site.embedding_spec,liftedDelta]
  rfl

theorem orientation_of_each_place (s : Site) (b : Bool) (j : Fin 3) :
    PadicInt.toZMod (liftedDelta s b j) =
      if b then -5*(2*(s.omegaValue:ZMod s.q)-1) else 5*(2*(s.omegaValue:ZMod s.q)-1) := by
  simp only [liftedDelta,alternating,map_mul,map_sub,Site.reduction_lift]
  cases s <;> cases b <;> fin_cases j <;> decide

end New.Selmer.ClassTransfer.Sextic.Ray
