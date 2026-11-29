import PairSumBoundary

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

variable {A : Type*} [CommRing A]

private theorem rotate_pair (ξ a b : A) (cubic : ξ^2+ξ+1=0) (h j : Fin 3) :
    weight ξ true (h-j)*a + weight ξ false (h+j)*b =
    weight ξ false j*(weight ξ true h*a+weight ξ false h*b) := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  have fourth : ξ^4=ξ := by rw [show 4=3+1 by decide,pow_succ,cube,one_mul]
  fin_cases h <;> fin_cases j <;> norm_num [weight,show -(1:Fin 3)=2 by decide,show -(2:Fin 3)=1 by decide] <;>
    ring_nf <;> simp only [cube,fourth] <;> ring

/-- The marked-pair rows and their rotations determine individual orbit readings
as soon as the positive orbit sum is known to vanish. -/
theorem individual_rotations (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (p m row : Fin 3 → A) (rowSum : row 0+row 1+row 2=0)
    (pairs : ∀ h j : Fin 3, p (h-j)+m (h+j)=weight ξ false j * row h)
    (total : ∑ i, p i=0) :
    ∀ j, p j=weight ξ true j * p 0 ∧ m j=weight ξ false j * m 0 := by
  obtain ⟨⟨a,b⟩,e⟩ := (coordinates_bijective k ξ cubic).2 (row 0,row 1)
  have e0 : a+b=row 0 := congrArg Prod.fst e
  have e1 : ξ*a+ξ^2*b=row 1 := congrArg Prod.snd e
  let pos := fun j ↦ weight ξ true j * a
  let neg := fun j ↦ weight ξ false j * b
  have rows (j : Fin 3) : pos j+neg j=row j := by
    fin_cases j
    · simpa [pos,neg,weight] using e0
    · simpa [pos,neg,weight] using e1
    · change ξ^2*a+ξ*b=row 2
      linear_combination (a+b)*cubic-e0-e1-rowSum
  have kill : (289:A)=0 := by simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
  have cancel3 (x : A) (h : 3 • x=0) : x=0 := by
    have inv : (193:A)*3=1 := by linear_combination 2*kill
    rw [nsmul_eq_mul] at h
    change (3:A)*x=0 at h
    calc x = ((193:A)*3)*x := by rw [inv,one_mul]
         _ = 0 := by rw [mul_assoc,h,mul_zero]
  have sum : ∑ i, p i = ∑ i, pos i := by
    rw [total]
    simp [pos,weight,Fin.sum_univ_three]
    linear_combination -a*cubic
  obtain ⟨hp,hm⟩ := equal_of_markers_and_sum p m pos neg (fun h j ↦
    (pairs h j).trans ((congrArg (weight ξ false j * ·) (rows h).symm).trans
      (rotate_pair ξ a b cubic h j).symm)) sum cancel3
  rw [hp,hm]
  intro j
  simp [pos,neg,weight]

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
