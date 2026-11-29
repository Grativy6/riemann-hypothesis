import PlaceBlocks
import LocalLogs289
import WeightedOrbits

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray

open Function MonoidHom Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 2869771) := ⟨New.Selmer.LengthAudit.CrossReadings.atFirst.prime⟩
private local instance : Fact (Nat.Prime 12622943) := ⟨New.Selmer.LengthAudit.CrossReadings.atSecond.prime⟩

namespace Site

def entry (s : Site) (b : Bool) (j : Fin 3) : (𝔸f F)ˣ →* Multiplicative (ZMod 289) :=
  s.localLog.comp (s.input (s.embedding (assignment b j)))

theorem entry_keep (s : Site) (b : Bool) (j : Fin 3) (x : (𝔸f F)ˣ) :
    s.entry b j (keepPair x) = s.entry b j x :=
  congrArg s.localLog (s.input_kept _ _)

theorem unit_entry (s : Site) (b : Bool) (j i : Fin 3) :
    (s.entry b j (principalIdele (UnitTest.shiftOne i).val)).toAdd =
      (s.firstRow (indexAt b j i) : ZMod 289) := by
  unfold entry
  rw [MonoidHom.comp_apply,s.input_principal]
  let l := indexAt b j i
  let e := s.embedding (assignment b j)
  let x := Units.map e.toMonoidHom (UnitTest.shiftOne i).val
  let a : ℤ_[s.q] := s.liftInt l+1
  have val : x.val=(a : ℚ_[s.q]) := by
    change e ((numberRoots.symm i).val+1) = _
    rw [map_add,map_one,s.embedding_spec]
    rfl
  have res : PadicInt.toZMod a = s.roots l+1 := by simp [a,s.reduction_lift]
  have nz (k : Fin 3) : s.roots k+1≠0 := by cases s <;> fin_cases k <;> decide
  exact s.local_log_unit x a val (res ▸ nz l) (s.firstRow l) (res ▸ s.first_powers l)

theorem prime_entry (s : Site) (b : Bool) (j i : Fin 3) :
    (s.entry b j (principalIdele (UnitTest.shiftThree i).val)).toAdd =
      (s.secondRow (indexAt b j i) : ZMod 289) := by
  unfold entry
  rw [MonoidHom.comp_apply,s.input_principal]
  let l := indexAt b j i
  let e := s.embedding (assignment b j)
  let x := Units.map e.toMonoidHom (UnitTest.shiftThree i).val
  let a : ℤ_[s.q] := s.liftInt l+3
  have val : x.val=(a : ℚ_[s.q]) := by
    change e ((numberRoots.symm i).val+3) = _
    rw [map_add,map_ofNat,s.embedding_spec]
    rfl
  have res : PadicInt.toZMod a = s.roots l+3 := by simp [a,s.reduction_lift,map_ofNat]
  have nz (k : Fin 3) : s.roots k+3≠0 := by cases s <;> fin_cases k <;> decide
  exact s.local_log_unit x a val (res ▸ nz l) (s.secondRow l) (res ▸ s.second_powers l)

end Site

variable {A : Type*} [CommRing A]

def scaleReading (k : ZMod 289 →+* A) (weight : A) : Multiplicative (ZMod 289) →* Multiplicative A where
  toFun z := ofAdd (weight * k z.toAdd)
  map_one' := by change weight * k 0 = 0; simp
  map_mul' x y := by change weight * k (x.toAdd+y.toAdd) = _; rw [map_add,mul_add]; rfl

def siteReading (k : ZMod 289 →+* A) (ξ : A) (s : Site) (a b : A) : (𝔸f F)ˣ →* Multiplicative A :=
  ∏ j : Fin 3, ((scaleReading k (weight ξ true j*a)).comp (s.entry true j) *
    (scaleReading k (weight ξ false j*b)).comp (s.entry false j))

theorem site_value (k : ZMod 289 →+* A) (ξ : A) (s : Site) (a b : A) (x : (𝔸f F)ˣ) :
    (siteReading k ξ s a b x).toAdd =
    ∑ j : Fin 3, (weight ξ true j * a * k (s.entry true j x).toAdd +
                  weight ξ false j * b * k (s.entry false j x).toAdd) := by
  simp only [siteReading,MonoidHom.finsetProd_apply,MonoidHom.mul_apply,MonoidHom.comp_apply,toAdd_prod,toAdd_mul]
  rfl

def pairReading (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) : (𝔸f F)ˣ →* Multiplicative A :=
  siteReading k ξ .first (t .first true) (t .first false) *
  siteReading k ξ .second (t .second true) (t .second false)

def localReadings (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) (w : PairPlace) :
    (LocField (underlying w))ˣ →* Multiplicative A := (pairReading k ξ t).comp (locIdele (underlying w))

/-- The finite product of the specified local characters is the weighted idele character itself. -/
theorem product_local (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) (x : (𝔸f F)ˣ) :
    productReading (localReadings k ξ t) x = pairReading k ξ t x := by
  have atPairs : productReading (localReadings k ξ t) x = pairReading k ξ t (keepPair x) := by
    simp only [productReading,localReadings,MonoidHom.finsetProd_apply,MonoidHom.comp_apply,keepPair,map_prod]
  have same (s : Site) (a b : A) : siteReading k ξ s a b (keepPair x) = siteReading k ξ s a b x := by
    apply Multiplicative.toAdd.injective
    simp only [site_value,s.entry_keep]
  rw [atPairs,pairReading,MonoidHom.mul_apply,MonoidHom.mul_apply,same,same]

def globalOrbit (ξ : A) (t : Site → Bool → A) (r : Site → Fin 3 → ℕ) (i : Fin 3) : A :=
  orbit ξ (t .first true) (t .first false) (fun j ↦ (r .first j : A)) i +
  orbit ξ (t .second true) (t .second false) (fun j ↦ (r .second j : A)) i

theorem unit_product (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) (i : Fin 3) :
    (productReading (localReadings k ξ t) (principalIdele (UnitTest.shiftOne i).val)).toAdd =
      globalOrbit ξ t Site.firstRow i := by
  simp only [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,site_value,Site.unit_entry,map_natCast]
  rfl

theorem prime_product (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A) (i : Fin 3) :
    (productReading (localReadings k ξ t) (principalIdele (UnitTest.shiftThree i).val)).toAdd =
      globalOrbit ξ t Site.secondRow i := by
  simp only [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,site_value,Site.prime_entry,map_natCast]
  rfl

theorem rotate_readings (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (r : Site → Fin 3 → ℕ) (i : Fin 3) :
    globalOrbit ξ t r (i+1) = ξ^2 * globalOrbit ξ t r i := by
  simp only [globalOrbit,orbit_rotation ξ _ _ cubic, mul_add]

end New.Selmer.ClassTransfer.Sextic.Ray
