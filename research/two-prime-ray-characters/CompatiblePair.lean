import PairCharacters

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray

open Function Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 2869771) := ⟨New.Selmer.LengthAudit.CrossReadings.atFirst.prime⟩
private local instance : Fact (Nat.Prime 12622943) := ⟨New.Selmer.LengthAudit.CrossReadings.atSecond.prime⟩

variable {A : Type*} [CommRing A]

def Z (t : Site → Bool → A) (s : Site) := t s true + t s false
def W (ξ : A) (t : Site → Bool → A) (s : Site) := ξ*t s true+ξ^2*t s false

private def drow (f : Fin 3 → ℕ) (i : Fin 3) : ZMod 289 := (f i : ZMod 289)-(f 2 : ZMod 289)

private theorem row_formula (k : ZMod 289 →+* A) (ξ a b : A) (cubic : ξ^2+ξ+1=0) (f : Fin 3 → ℕ) :
    orbit ξ a b (fun j ↦ (f j:A)) 0 =
      k (drow f 0)*(a+b)+k (drow f 1)*(ξ*a+ξ^2*b) := by
  rw [orbit_zero ξ a b cubic]
  simp [drow]

theorem unit_equation (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A) :
    globalOrbit ξ t Site.firstRow 0 =
      203*Z t .first + 273*W ξ t .first + 21*Z t .second + 154*W ξ t .second := by
  unfold globalOrbit
  rw [row_formula k _ _ _ cubic,row_formula k _ _ _ cubic]
  rw [show drow Site.first.firstRow 0=203 by decide,show drow Site.first.firstRow 1=273 by decide,
    show drow Site.second.firstRow 0=21 by decide,show drow Site.second.firstRow 1=154 by decide]
  simp only [map_ofNat,Z,W]
  ring

theorem prime_equation (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A) :
    globalOrbit ξ t Site.secondRow 0 =
      181*Z t .first + 148*W ξ t .first + 249*Z t .second + 12*W ξ t .second := by
  unfold globalOrbit
  rw [row_formula k _ _ _ cubic,row_formula k _ _ _ cubic]
  rw [show drow Site.first.secondRow 0=181 by decide,show drow Site.first.secondRow 1=148 by decide,
    show drow Site.second.secondRow 0=249 by decide,show drow Site.second.secondRow 1=12 by decide]
  simp only [map_ofNat,Z,W]
  ring

private theorem killed (k : ZMod 289 →+* A) : (289 : A)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)

private def rotate (ξ : A) : Multiplicative A →* Multiplicative A where
  toFun x := ofAdd (ξ^2*x.toAdd)
  map_one' := by change ξ^2*0=0; exact mul_zero _
  map_mul' x y := by change ξ^2*(x.toAdd+y.toAdd)=_; rw [mul_add]; rfl

/-- The original two-prime local logarithms glue to a unique character on the
cubic kernel exactly on the stated graph over the two coordinates at the first prime.
The coefficient ring can be any commutative algebra receiving Z/289. -/
theorem ray_iff_transfer (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)] :
    (∃! μ : character.ker →* Multiplicative A, Continuous μ ∧
      ∀ (v : idelesUnitOff S17) (g : character.ker), artinMap character.ker v.val=g →
        μ g = productReading (localReadings k ξ t) v.val) ↔
      (Z t .second = 257*Z t .first+51*W ξ t .first ∧
       W ξ t .second = 95*Z t .first+254*W ξ t .first) := by
  have exp (v : Multiplicative A) : v^(17^2)=1 := by
    apply Multiplicative.toAdd.injective
    change (289:ℕ) • v.toAdd = 0
    simp [nsmul_eq_mul,killed k]
  have first (j : Fin 3) : productReading (localReadings k ξ t) (principalIdele (UnitTest.shiftOne (j+1)).val) =
      rotate ξ (productReading (localReadings k ξ t) (principalIdele (UnitTest.shiftOne j).val)) := by
    apply Multiplicative.toAdd.injective
    exact (unit_product k ξ t (j+1)).trans ((rotate_readings ξ cubic t Site.firstRow j).trans
      (congrArg (ξ^2 * ·) (unit_product k ξ t j).symm))
  have second (j : Fin 3) : productReading (localReadings k ξ t) (principalIdele (UnitTest.shiftThree (j+1)).val) =
      rotate ξ (productReading (localReadings k ξ t) (principalIdele (UnitTest.shiftThree j).val)) := by
    apply Multiplicative.toAdd.injective
    exact (prime_product k ξ t (j+1)).trans ((rotate_readings ξ cubic t Site.secondRow j).trans
      (congrArg (ξ^2 * ·) (prime_product k ξ t j).symm))
  rw [← UnitTest.pair_ray_iff_two_of_rotation 2 exp (localReadings k ξ t) (rotate ξ) first second]
  change ((productReading (localReadings k ξ t) (principalIdele (UnitTest.shiftOne 0).val)).toAdd = 0 ∧
    (productReading (localReadings k ξ t) (principalIdele (UnitTest.shiftThree 0).val)).toAdd = 0) ↔ _
  rw [unit_product,prime_product,unit_equation k ξ cubic,prime_equation k ξ cubic]
  exact New.Selmer.LengthAudit.CrossReadings.full_unit_equations (killed k) _ _ _ _

/-- The change from the two conjugate local readings to Z,W is invertible even
with nilpotents in the coefficient ring. The square of the denominator is -3. -/
theorem coordinates_bijective (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) :
    Bijective (fun t : A×A ↦ (t.1+t.2,ξ*t.1+ξ^2*t.2)) := by
  let d := ξ^2-ξ
  have inv : d*(96*d)=1 := by
    dsimp [d]
    linear_combination (96*ξ^2-288*ξ+288)*cubic - killed k
  let unmix (z w : A) := (96*d)*(w-ξ*z)
  have solve (z w : A) : d*unmix z w=w-ξ*z := by
    change d*((96*d)*(w-ξ*z))=_
    rw [←mul_assoc,inv,one_mul]
  constructor
  · rintro ⟨a,b⟩ ⟨c,e⟩ eq
    obtain ⟨z,w⟩ := Prod.mk.inj eq
    have diff : d*(b-e)=0 := by dsimp [d];linear_combination w-ξ*z
    have h : b-e=0 := calc
      b-e = (d*(96*d))*(b-e) := by rw [inv,one_mul]
      _ = (96*d)*(d*(b-e)) := by ring
      _ = 0 := by rw [diff,mul_zero]
    exact Prod.ext (by linear_combination z-h) (sub_eq_zero.1 h)
  · rintro ⟨z,w⟩
    refine ⟨⟨z-unmix z w,unmix z w⟩,Prod.ext (by simp) ?_⟩
    have h := solve z w
    dsimp [d] at h
    change ξ*(z-unmix z w)+ξ^2*unmix z w=w
    linear_combination h

end New.Selmer.ClassTransfer.Sextic.Ray
