import AuxiliaryFrames

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray

open Function

/-- At the positive place a cyclic relabelling adds one to the residue index.
The conjugate place uses the opposite cyclic order. -/
def indexAt (positive : Bool) (j i : Fin 3) : Fin 3 := if positive then j+i else j-i

def assignment (positive : Bool) (j : Fin 3) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (indexAt positive j) ((by decide : ∀ b j, Bijective (indexAt b j)) positive j)

variable {A : Type*} [CommRing A]

def weight (ξ : A) (positive : Bool) : Fin 3 → A :=
  if positive then ![1,ξ,ξ^2] else ![1,ξ^2,ξ]

def orbit (ξ a b : A) (row : Fin 3 → A) (i : Fin 3) : A :=
  ∑ j : Fin 3, (weight ξ true j * a * row (indexAt true j i) +
    weight ξ false j * b * row (indexAt false j i))

theorem orbit_zero (ξ a b : A) (cubic : ξ^2+ξ+1=0) (row : Fin 3 → A) :
    orbit ξ a b row 0 = (row 0-row 2)*(a+b)+(row 1-row 2)*(ξ*a+ξ^2*b) := by
  simp [orbit,weight,indexAt,Fin.sum_univ_three]
  linear_combination (row 2 * (a+b)) * cubic

theorem orbit_rotation (ξ a b : A) (cubic : ξ^2+ξ+1=0) (row : Fin 3 → A) (i : Fin 3) :
    orbit ξ a b row (i+1) = ξ^2 * orbit ξ a b row i := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  have fourth : ξ^4=ξ := by rw [show 4=3+1 by decide,pow_succ,cube,one_mul]
  fin_cases i <;> norm_num [orbit,weight,indexAt,Fin.sum_univ_three] <;>
    ring_nf <;> simp only [cube,fourth,show -(1:Fin 3)=2 by decide,show -(2:Fin 3)=1 by decide] <;> ring

end New.Selmer.ClassTransfer.Sextic.Ray
