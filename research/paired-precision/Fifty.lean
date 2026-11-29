import BothPrimes

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both

open Function NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {A : Type*} [CommRing A]

/-- Primitive homogeneous slope pairs exclude a common solution when the commutator is
injective. No slope, scalar or element of the receiving module is canceled. -/
theorem projective_commutator {M : Type*} [AddCommGroup M] [Module A M] (L R : M →ₗ[A] M)
    (separates : Injective (L.comp R-R.comp L)) {d e s t : A}
    (first : IsCoprime d s) (second : IsCoprime e t)
    (v : M) (one : d • v=s • L v) (two : e • v=t • R v) : v=0 := by
  have moved : s • L (t • R v)=t • R (s • L v) := by
    rw [← two,← one,map_smul,map_smul,smul_comm s e,← one,smul_comm t d,← two,smul_comm]
  have canceled : (s*t) • v=0 := by
    apply separates
    rw [map_smul,map_zero]
    change (s*t) • (L (R v)-R (L v))=0
    rw [smul_sub,sub_eq_zero]
    calc (s*t) • L (R v) = s • L (t • R v) := by rw [map_smul,mul_smul]
         _ = t • R (s • L v) := moved
         _ = (s*t) • R (L v) := by rw [map_smul,mul_comm s t,mul_smul]
  have st : t • (s • v)=0 := by rw [←mul_smul,mul_comm t s,canceled]
  have se : e • (s • v)=0 := by
    calc e • (s • v)=s • (e • v) := smul_comm _ _ _
         _ = R ((s*t) • v) := by rw [two,map_smul,mul_smul]
         _ = 0 := by rw [canceled,map_zero]
  obtain ⟨i,j,bezout⟩ := second
  have sv : s • v=0 := by
    calc s • v=(i*e+j*t) • (s • v) := by rw [bezout,one_smul]
         _ = 0 := by rw [add_smul,mul_smul,mul_smul,se,st,smul_zero,smul_zero,add_zero]
  have dv : d • v=0 := by rw [one,←map_smul,sv,map_zero]
  obtain ⟨a,b,bezout'⟩ := first
  calc v=(a*d+b*s) • v := by rw [bezout',one_smul]
       _ = 0 := by rw [add_smul,mul_smul,mul_smul,dv,sv,smul_zero,smul_zero,add_zero]

def rowMap (a b c d : A) : (A×A) →ₗ[A] (A×A) where
  toFun v := (a*v.1+b*v.2,c*v.1+d*v.2)
  map_add' x y := by apply Prod.ext <;> dsimp <;> ring
  map_smul' x v := by apply Prod.ext <;> dsimp <;> ring

private theorem row_injective (a b c d : A) (unit : IsUnit (a*d-b*c)) :
    Injective (rowMap a b c d) := by
  rintro ⟨x,y⟩ ⟨z,w⟩ eq
  obtain ⟨ex,ey⟩ := Prod.mk.inj eq
  apply Prod.ext
  · apply unit.mul_right_injective
    change (a*d-b*c)*x=(a*d-b*c)*z
    linear_combination d*ex-b*ey
  · apply unit.mul_right_injective
    change (a*d-b*c)*y=(a*d-b*c)*w
    linear_combination a*ey-c*ex

def firstMatrix : (A×A) →ₗ[A] (A×A) := rowMap 185 57 206 239
def unitTransfer : (A×A) →ₗ[A] (A×A) := rowMap 257 51 95 254
def rawSecond : (A×A) →ₗ[A] (A×A) := rowMap 173 53 81 105
def secondMatrix : (A×A) →ₗ[A] (A×A) := rowMap 61 154 155 126
def commMatrix : (A×A) →ₗ[A] (A×A) := rowMap 231 13 182 58

private theorem modulus (k : ZMod 289 →+* A) : (289:A)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)

theorem transfer_injective (k : ZMod 289 →+* A) : Injective (unitTransfer (A:=A)) := by
  apply row_injective
  have u : IsUnit ((257:ZMod 289)*254-51*95) := isUnit_iff_exists_inv.2 ⟨-9,by decide⟩
  simpa only [map_sub,map_mul,map_ofNat] using u.map k

theorem second_in_first_frame (k : ZMod 289 →+* A) (v : A×A) :
    unitTransfer (secondMatrix v)=rawSecond v := by
  rcases v with ⟨x,y⟩
  apply Prod.ext
  · change 257*(61*x+154*y)+51*(155*x+126*y)=173*x+53*y
    linear_combination (81*x+159*y)*modulus k
  · change 95*(61*x+154*y)+254*(155*x+126*y)=81*x+105*y
    linear_combination (156*x+161*y)*modulus k

theorem shifted_commutator (k : ZMod 289 →+* A) (n m : A) :
    let L := n • LinearMap.id - firstMatrix (A:=A)
    let R := m • LinearMap.id - secondMatrix (A:=A)
    L.comp R-R.comp L=commMatrix := by
  dsimp only
  apply LinearMap.ext
  rintro ⟨x,y⟩
  apply Prod.ext
  · dsimp [firstMatrix,secondMatrix,commMatrix,rowMap]
    linear_combination (-80*x-16*y)*modulus k
  · dsimp [firstMatrix,secondMatrix,commMatrix,rowMap]
    linear_combination (-18*x+79*y)*modulus k

theorem commutator_determinant (k : ZMod 289 →+* A) :
    (231*58-13*182:A)=50 ∧ IsUnit (50:A) := by
  refine ⟨?_,?_⟩
  · linear_combination 38*modulus k
  · have u : IsUnit (50:ZMod 289) := isUnit_iff_exists_inv.2 ⟨237,by decide⟩
    simpa only [map_ofNat] using u.map k

/-- The two actual marked prime pairs, in either finite slope, force both coordinates to zero.
The two arithmetic lifts are independent; their offsets cancel out of the commutator. -/
theorem projective_site_coordinates (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (norm : ∀ h : character.ker, z h.val=(μ h).toAdd)
    (f : Site → Gal(Ω/E)) (hf : ∀ s, IsFrob (closureAt (slot s)) (sitePlace (slot s)).q (f s))
    (lead slope : Site → A) (primitive : ∀ s, IsCoprime (lead s) (slope s))
    (ties : ∀ s b, lead s*z (idOrConjInv b (lies (slot s)).tameGenerator)=
      slope s*z (idOrConjInv b (f s))) : Z t .first=0 ∧ W ξ t .first=0 := by
  let v := (Z t .first,W ξ t .first)
  let d (s : Site) := k (tameDigit (slot s))
  let n (s : Site) := k (shift s (hf s))
  let L := n .first • LinearMap.id-firstMatrix (A:=A)
  let R := n .second • LinearMap.id-secondMatrix (A:=A)
  have equations (s) := (scaled_sum_equations k ξ cubic t μ m z norm s (hf s) (lead s) (slope s)).1 (ties s)
  have one : (lead .first*d .first) • v=slope .first • L v := Prod.ext (equations .first).1 (equations .first).2
  let : TopologicalSpace (Multiplicative A) := ⊥
  let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  obtain ⟨ta,tb⟩ := fit_forces_graph k ξ cubic t μ (fits_of_matches k ξ t μ m)
  have g : (Z t .second,W ξ t .second)=unitTransfer v := Prod.ext ta tb
  have rh : (lead .second*d .second) • (Z t .second,W ξ t .second) =
      slope .second • (n .second • (Z t .second,W ξ t .second)-rawSecond v) :=
    Prod.ext (equations .second).1 (equations .second).2
  have two : (lead .second*d .second) • v=slope .second • R v := by
    apply transfer_injective k
    rw [map_smul,map_smul]
    change (lead .second*d .second) • unitTransfer v=slope .second • unitTransfer (n .second • v-secondMatrix v)
    rw [map_sub,map_smul,second_in_first_frame k,←g]
    exact rh
  have separates : Injective (L.comp R-R.comp L) := by
    rw [show L.comp R-R.comp L=commMatrix from shifted_commutator k _ _]
    apply row_injective
    rw [(commutator_determinant k).1]
    exact (commutator_determinant k).2
  have prim (s) : IsCoprime (lead s*d s) (slope s) := by
    obtain ⟨i,j,h⟩ := primitive s
    obtain ⟨di,inverse⟩ := isUnit_iff_exists_inv.1 ((tame_digit_unit (slot s)).map k)
    refine ⟨i*di,j,?_⟩
    calc (i*di)*(lead s*d s)+j*slope s = i*lead s*(d s*di)+j*slope s := by ring
         _ = 1 := by rw [show d s*di=1 from inverse,mul_one,h]
  have eq := projective_commutator L R separates (prim .first) (prim .second) v one two
  exact Prod.mk.inj eq

theorem both_site_coordinates (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (norm : ∀ h : character.ker, z h.val=(μ h).toAdd)
    (f : Site → Gal(Ω/E)) (hf : ∀ s, IsFrob (closureAt (slot s)) (sitePlace (slot s)).q (f s))
    (slope : Site → A) (ties : ∀ s b, z (idOrConjInv b (lies (slot s)).tameGenerator)=
      slope s*z (idOrConjInv b (f s))) : Z t .first=0 ∧ W ξ t .first=0 := by
  apply projective_site_coordinates k ξ cubic t μ m z norm f hf (fun _ ↦ 1) slope
    (fun s ↦ ⟨1,0,by ring⟩)
  simpa only [one_mul] using ties

theorem projective_ties_kill_family (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E))
    (markedγ : character γ=xi) {a b : A} {z : Gal(Ω/E) → A} (rep : Realizes k r γ a b z)
    (f : Site → Gal(Ω/E)) (hf : ∀ s, IsFrob (closureAt (slot s)) (sitePlace (slot s)).q (f s))
    (lead slope : Site → A) (primitive : ∀ s, IsCoprime (lead s) (slope s))
    (ties : ∀ s b, lead s*z (idOrConjInv b (lies (slot s)).tameGenerator)=
      slope s*z (idOrConjInv b (f s))) : z=0 := by
  obtain ⟨t,μ,_,_,m,norm⟩ := rep
  have cubic := (aligned_weight r γ markedγ).1
  obtain ⟨zz,ww⟩ := projective_site_coordinates k _ cubic t μ m z norm.2.2 f hf lead slope primitive ties
  have eq : (t .first true,t .first false)=(0,0) := by
    apply (coordinates_bijective k _ cubic).1
    exact Prod.ext (by simpa [Z] using zz) (by simpa [W] using ww)
  obtain ⟨x,y⟩ := Prod.mk.inj eq
  apply zero_of_site k r γ markedγ t μ m z norm .first
  intro b
  cases b <;> assumption

theorem both_prime_ties_kill_family (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E))
    (markedγ : character γ=xi) {a b : A} {z : Gal(Ω/E) → A} (rep : Realizes k r γ a b z)
    (f : Site → Gal(Ω/E)) (hf : ∀ s, IsFrob (closureAt (slot s)) (sitePlace (slot s)).q (f s))
    (slope : Site → A) (ties : ∀ s b, z (idOrConjInv b (lies (slot s)).tameGenerator)=
      slope s*z (idOrConjInv b (f s))) : z=0 := by
  apply projective_ties_kill_family k r γ markedγ rep f hf (fun _ ↦ 1) slope
    (fun s ↦ ⟨1,0,by ring⟩)
  simpa only [one_mul] using ties

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Both
