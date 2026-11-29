import ComplexReflection

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

variable {A : Type*} [CommRing A]

theorem square_root (ξ : A) (cubic : ξ^2+ξ+1=0) : (ξ^2)^2+ξ^2+1=0 := by
  linear_combination (ξ^2-ξ+1)*cubic

theorem square_weight (ξ : A) (cubic : ξ^2+ξ+1=0) (b : Bool) (j : Fin 3) :
    weight (ξ^2) b j=weight ξ (!b) j := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  have four : ξ^4=ξ := by rw [show 4=3+1 by decide,pow_succ,cube,one_mul]
  cases b <;> fin_cases j <;> simp [weight,←pow_mul,four]

def reflectionWeight (ξ : A) := weight ξ false reflectedZero
def reflectedParameters (ξ : A) (t : Site → Bool → A) (s : Site) (b : Bool) :=
  reflectionWeight ξ*t s (!b)

theorem reflection_weight_unit (ξ : A) (cubic : ξ^2+ξ+1=0) : IsUnit (reflectionWeight ξ) := by
  have cube : ξ^3=1 := by linear_combination (ξ-1)*cubic
  have isUnit : IsUnit ξ := isUnit_iff_exists_inv.2 ⟨ξ^2,by linear_combination cube⟩
  generalize hd : reflectedZero=j
  unfold reflectionWeight;rw [hd]
  fin_cases j <;> simp [weight,isUnit,isUnit.pow]

theorem reflect_site (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (s : Site) (a b : A) (x : (𝔸f F)ˣ) :
    (siteReading k ξ s a b (forward mirror x)).toAdd =
    (siteReading k (ξ^2) s (reflectionWeight ξ*b) (reflectionWeight ξ*a) x).toAdd := by
  simp only [site_value,entry_reflect,Bool.not_true,Bool.not_false,Finset.sum_add_distrib,mul_assoc]
  rw [rotate_weighted_sum ξ cubic true reflectedZero (fun j ↦ a*k (s.entry false j x).toAdd),
    rotate_weighted_sum ξ cubic false reflectedZero (fun j ↦ b*k (s.entry true j x).toAdd)]
  simp only [Finset.mul_sum,square_weight ξ cubic,Bool.not_true,Bool.not_false,reflectionWeight]
  rw [add_comm]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro j hj <;> ring

theorem reflect_product (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (x : (𝔸f F)ˣ) :
    productReading (localReadings k ξ t) (forward mirror x)=
      productReading (localReadings k (ξ^2) (reflectedParameters ξ t)) x := by
  apply Multiplicative.toAdd.injective
  simp only [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,reflect_site k ξ cubic,reflectedParameters]
  rfl

/-- Reflection of the actual global character has the squared local cube
root and switches its two coefficients, with one common unit factor. -/
theorem reflected_matches (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ) :
    Matches k (ξ^2) (reflectedParameters ξ t) (μ.comp mirrorKernel) := by
  intro v h symbol
  change μ (mirrorKernel h)=_
  rw [m ⟨_,forward_allowed mirror v.property⟩ _ (mirror_artin h v.val symbol),reflect_product k ξ cubic]

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
