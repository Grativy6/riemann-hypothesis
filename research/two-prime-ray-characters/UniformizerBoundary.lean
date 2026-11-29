import CompatiblePair

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray

open Valued NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 2869771) := ⟨New.Selmer.LengthAudit.CrossReadings.atFirst.prime⟩
private local instance : Fact (Nat.Prime 12622943) := ⟨New.Selmer.LengthAudit.CrossReadings.atSecond.prime⟩

/-- The ordinary local order, read additively modulo 17. -/
def orderReading (w : FinPlace F) : (LocField w)ˣ →* Multiplicative (ZMod 17) where
  toFun x := ofAdd ((-(v x.val).log : ℤ) : ZMod 17)
  map_one' := by change ((-(v (1:(LocField w)ˣ).val).log : ℤ) : ZMod 17)=0; simp
  map_mul' a b := by
    change ((-(v (a*b).val).log : ℤ) : ZMod 17) = _ + _
    simp
    exact add_comm _ _

def changeUniformizer (selected w : PairPlace) : (LocField (underlying w))ˣ →* Multiplicative (ZMod 17) :=
  if selected=w then orderReading (underlying w) else 1

theorem invisible_on_allowed_ideles (selected : PairPlace) (x : idelesUnitOff S17) :
    productReading (changeUniformizer selected) x.val = 1 := by
  simp only [productReading,MonoidHom.finsetProd_apply,MonoidHom.comp_apply]
  apply Finset.prod_eq_one
  intro w _
  by_cases h : selected=w
  · have val : v (ideleAt (underlying w) x.val).val=1 :=
      mem_idelesUnitOff.1 x.property (underlying w) (underlying_off_seventeen w)
    simp only [changeUniformizer,h,↓reduceIte]
    change ((-(v (ideleAt (underlying w) x.val).val).log : ℤ) : ZMod 17)=0
    simp [val]
  · simp [changeUniformizer,h]

theorem visible_on_uniformizer (w : PairPlace) :
    (productReading (changeUniformizer w) (locIdele (underlying w) (uniformizer (underlying w)))).toAdd = 1 := by
  rw [at_one_place]
  simp only [changeUniformizer,↓reduceIte]
  change ((-(v (uniformizer (underlying w)).val).log : ℤ) : ZMod 17)=1
  simp

/-- The modified local order is invisible on every allowed unit and has a
unique global extension there, namely the trivial character. It still reads
one on the selected local uniformiser. -/
theorem only_trivial_fits (w : PairPlace) (μ : character.ker →* Multiplicative (ZMod 17)) :
    (Continuous μ ∧ ∀ (x : idelesUnitOff S17) (g : character.ker),
      artinMap character.ker x.val=g → μ g=productReading (changeUniformizer w) x.val) ↔ μ=1 := by
  have trivial : Continuous (1 : character.ker →* Multiplicative (ZMod 17)) ∧
      ∀ (x : idelesUnitOff S17) (g : character.ker), artinMap character.ker x.val=g →
      (1 : character.ker →* Multiplicative (ZMod 17)) g=productReading (changeUniformizer w) x.val :=
    ⟨continuous_const,fun x _ _ ↦ (invisible_on_allowed_ideles w x).symm⟩
  have exp (a : Multiplicative (ZMod 17)) : a ^ (17^1)=1 := by
    simpa only [pow_one] using (by decide : ∀ z : Multiplicative (ZMod 17), z ^ 17 = 1) a
  have existsOne := (pair_ray_iff 1 exp (changeUniformizer w)).1
    (fun a h ↦ invisible_on_allowed_ideles w ⟨principalIdele a,h⟩)
  exact ⟨fun h ↦ existsOne.unique h trivial,fun eq ↦ eq ▸ trivial⟩

end New.Selmer.ClassTransfer.Sextic.Ray
