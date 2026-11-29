import BaseAtAuxiliary

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField Pointwise

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

abbrev closureAt (p : Position) := placeOver (namedPlace p)

theorem lies (p : Position) : IsPlaceOver (closureAt p) (sitePlace p) :=
  (namedPlace p).isPlaceOver_placeOver.isPlaceOver_below

/-- Restrict a base decomposition element to the actual sextic kernel. -/
def liftD (p : Position) (g : decompGroup Gal(Ω/E) (closureAt p)) : character.ker :=
  ⟨g.val,base_group_fixes p.1 (lies p) (base_above p) g.val g.property⟩

def liftI (p : Position) (g : inertiaGroup Gal(Ω/E) (closureAt p)) :
    inertiaGroup character.ker (closureAt p) := ⟨liftD p ⟨g.val,g.property.left⟩,g.property⟩

def tame (p : Position) : inertiaGroup character.ker (closureAt p) := liftI p (lies p).tameGenerator

def liftF (p : Position) {g : Gal(Ω/E)} (hf : IsFrob (closureAt p) (sitePlace p).q g) : character.ker :=
  liftD p ⟨g,hf.left⟩
theorem liftF_isFrob (p : Position) {g : Gal(Ω/E)} (hf : IsFrob (closureAt p) (sitePlace p).q g) :
    IsFrob (closureAt p) p.1.q (liftF p hf) := by rw [←base_norm p];exact hf

/-- The log homomorphism is sampled at precisely the slot of the given place. -/
def slotLog (p : Position) (u : (LocField (namedPlace p))ˣ) : ZMod 289 :=
  (p.1.entry p.2.1 p.2.2 (locIdele (namedPlace p) u)).toAdd

private theorem off_slot (a p : Position) (ne : a≠p) (u : (LocField (namedPlace p))ˣ) :
    a.1.entry a.2.1 a.2.2 (locIdele (namedPlace p) u)=1 := by
  let e := a.1.embedding (assignment a.2.1 a.2.2)
  have same : a.1.input e (locIdele (namedPlace p) u)=a.1.input e 1 := by
    apply a.1.same_input_at
    change ideleAt (namedPlace a) (locIdele (namedPlace p) u)=_
    rw [ideleAt_locIdele_of_ne (named_injective.ne ne) _,map_one]
    rfl
  change a.1.localLog (a.1.input e _)=1
  rw [same,map_one,map_one]

variable {A : Type*} [CommRing A]

def unitWeight (ξ : A) (t : Site → Bool → A) (p : Position) := weight ξ p.2.1 p.2.2*t p.1 p.2.1

theorem single_value (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (p : Position) (u : (LocField (namedPlace p))ˣ) :
    (productReading (localReadings k ξ t) (locIdele (namedPlace p) u)).toAdd = unitWeight ξ t p*k (slotLog p u) := by
  let x := locIdele (namedPlace p) u
  have part (s : Site) (b : Bool) : ∑ j, weight ξ b j*t s b*k (s.entry b j x).toAdd =
      if (s,b)=(p.1,p.2.1) then unitWeight ξ t p*k (slotLog p u) else 0 := by
    rw [Finset.sum_eq_single p.2.2]
    · by_cases hit : (s,b)=(p.1,p.2.1)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj hit
        rw [ite_eq_left rfl]
        rfl
      · have away : (s,b,p.2.2)≠p := by
          intro eq
          exact hit (congrArg (fun v : Position ↦ (v.1,v.2.1)) eq)
        rw [ite_eq_right hit,show s.entry b p.2.2 x=1 from off_slot _ p away u,toAdd_one,map_zero,mul_zero]
    · intro j _ ne
      have away : (s,b,j)≠p := fun eq ↦ ne (congrArg (fun v : Position ↦ v.2.2) eq)
      rw [show s.entry b j x=1 from off_slot _ p away u,toAdd_one,map_zero,mul_zero]
    · simp
  change (productReading (localReadings k ξ t) x).toAdd=_
  simp only [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,site_value,Finset.sum_add_distrib,part]
  rcases p with ⟨s,b,j⟩
  cases s <;> cases b <;> simp

/-- Choose one local Artin preimage before introducing a coefficient ring.
The resulting residue digit can be used for every character in the family. -/
def inertiaUnit (p : Position) (g : inertiaGroup character.ker (closureAt p)) :
    (LocField (namedPlace p))ˣ :=
  ((namedPlace p).isPlaceOver_placeOver.exists_localArtin_eq_of_mem_inertiaGroup g.property).choose

def digit (p : Position) (g : inertiaGroup character.ker (closureAt p)) : ZMod 289 := slotLog p (inertiaUnit p g)

theorem digit_reads (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ) (p : Position)
    (g : inertiaGroup character.ker (closureAt p)) :
    (μ g.val).toAdd=unitWeight ξ t p*k (digit p g) := by
  let h := (namedPlace p).isPlaceOver_placeOver
  obtain ⟨isUnit,localEq⟩ := (h.exists_localArtin_eq_of_mem_inertiaGroup g.property).choose_spec
  have matched : artinMap character.ker (locIdele (namedPlace p) (inertiaUnit p g))=g.val := by
    rw [artinMap_locIdele];exact h.artinAt_eq_of_localArtin_eq localEq
  rw [m ⟨_,locIdele_mem_idelesUnitOff isUnit⟩ _ matched,single_value]
  rfl

def tameDigit (p : Position) : ZMod 289 := digit p (tame p)

theorem base_tame_reading (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (z : Gal(Ω/E) → A) (restricts : ∀ h : character.ker, z h.val=(μ h).toAdd) (p : Position) :
    z (lies p).tameGenerator=unitWeight ξ t p*k (tameDigit p) :=
  (restricts (tame p).val).trans (digit_reads k ξ t μ m p (tame p))

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
