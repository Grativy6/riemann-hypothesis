import CyclicDatum

noncomputable section
open New New.Selmer Module Matrix.Module Hearthline.CyclicDatum

namespace Hearthline.MarkedTwist

variable {R O B : Type} [CommRing R] [CommRing O] [AddCommGroup B] [Module O B]

def weight (d : Datum) (g : G) : ℕ := (d.char g).toAdd.val
@[simp] theorem weight_mark (d : Datum) : weight d d.mark = 1 := by rw [weight,d.at_mark]; rfl

theorem value_mul (d : Datum) (g h : G) :
    (d.char (g*h)).toAdd = (d.char g).toAdd + (d.char h).toAdd := by rw [map_mul]; rfl

theorem mark_power (d : Datum) (k : ℕ) : (d.char (d.mark^k)).toAdd = (k : ZMod 289) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,value_mul,ih,d.at_mark,Nat.cast_succ]

/-- A fixed table of relations saying that each value is the indicated multiple of the
value at the mark. These rows are independent of both the coefficient map and the point. -/
def relations (R : Type) [CommRing R] (d : Datum) : Set (G →₀ Matrix Unit Unit R) :=
  Set.range fun g ↦ Finsupp.single g 1 - Finsupp.single d.mark ((weight d g : ℕ) : Matrix Unit Unit R)

theorem relations_iff (d : Datum) (e : R →+* O) (z : G → Unit → B) :
    z ∈ obeying (mapRel e '' relations R d) B ↔ ∀ g, z g () = weight d g • z d.mark () := by
  simp only [mem_obeying, relations, Set.forall_mem_image, Set.forall_mem_range]
  have each (g : G) :
      relEval B (mapRel e (Finsupp.single g (1 : Matrix Unit Unit R) -
        Finsupp.single d.mark ((weight d g : ℕ) : Matrix Unit Unit R))) z = 0 ↔
      z g () = weight d g • z d.mark () := by
    simp [mapRel, Finsupp.mapRange_sub', sub_eq_zero, funext_iff, Nat.cast_smul_eq_nsmul]
    exact ⟨fun h ↦ h (), fun h i ↦ by cases i; exact h⟩
  exact forall_congr' each

theorem action (d : Datum) (e : R →+* O) (t : O) (g : G) (v : Unit → B) :
    (pointTwist (fun _ : Unit ↦ d.char) (fun _ ↦ t) e (fun _ : G ↦ (1 : Matrix Unit Unit R)) g • v) () =
      (1+t)^(weight d g) • v () := by
  simp [pointTwist, universalChar, weight, Matrix.Module.smul_apply, Matrix.smul_apply]

abbrev system (d : Datum) (e : R →+* O) (t : O) (B : Type) [AddCommGroup B] [Module O B] :=
  selmerModule (pointTwist (fun _ : Unit ↦ d.char) (fun _ ↦ t) e (fun _ : G ↦ (1 : Matrix Unit Unit R)))
    places (mapRel e '' relations R d) B

private def fromResidues {m : ℕ} (b : B) (hb : m • b = 0) : ZMod m →+ B :=
  ZMod.lift m ⟨zmultiplesHom B b, by simpa using hb⟩

private theorem fromResidues_val {m : ℕ} [NeZero m] (b : B) (hb : m • b = 0) (r : ZMod m) :
    fromResidues b hb r = r.val • b := by
  have one : fromResidues b hb 1 = b := by
    simpa [fromResidues] using ZMod.lift_coe (n := m)
      (f := ⟨zmultiplesHom B b, by simpa using hb⟩) (1 : ℤ)
  calc
    fromResidues b hb r = fromResidues b hb (r.val • (1 : ZMod m)) := by simp [nsmul_eq_mul]
    _ = r.val • b := by rw [map_nsmul, one]

private theorem power_fixes {t : O} {b : B} (h : t • b = 0) (k : ℕ) :
    (1+t)^k • b = b := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,add_smul,one_smul,h,add_zero,ih]

/-- The cocycle rule at the product of the marked element with itself detects the
one remaining condition. It is also sufficient at every ordered pair of elements. -/
theorem mem_system (d : Datum) (e : R →+* O) (t : O) (z : G → Unit → B) :
    z ∈ system d e t B ↔ (∀ g, z g () = weight d g • z d.mark ()) ∧
      t • z d.mark () = 0 ∧ (289 : ℕ) • z d.mark () = 0 := by
  constructor
  · intro hz
    obtain ⟨coc,_,rows,_⟩ := mem_selmerModule_iff.1 hz
    have tab := (relations_iff d e z).1 rows
    refine ⟨tab,?_⟩
    have two : weight d (d.mark * d.mark) = 2 := by
      rw [weight,value_mul,d.at_mark]
      decide
    have eq := congrFun (coc d.mark d.mark) ()
    rw [tab (d.mark*d.mark), two, Pi.add_apply, action, weight_mark, pow_one, add_smul, one_smul,
      two_nsmul] at eq
    have killed : t • z d.mark () = 0 := add_eq_left.1 (add_left_cancel eq).symm
    have w : weight d (d.mark^288) = 288 := by rw [weight,mark_power]; rfl
    have w0 : weight d (d.mark^288*d.mark) = 0 := by rw [← pow_succ,weight,mark_power]; rfl
    have wrap := congrFun (coc (d.mark^288) d.mark) ()
    rw [Pi.add_apply,action,tab (d.mark^288*d.mark),tab (d.mark^288),w0,w,zero_nsmul,
      power_fixes killed] at wrap
    exact ⟨killed,by simpa only [show (289:ℕ) = 288+1 from rfl,add_nsmul,one_nsmul] using wrap.symm⟩
  · rintro ⟨tab,killed,tors⟩
    let b := z d.mark ()
    have table (g : G) : z g () = fromResidues b tors (d.char g).toAdd := by
      rw [fromResidues_val]
      exact tab g
    refine mem_selmerModule_iff.2 ⟨?_,?_,(relations_iff d e z).2 tab,?_⟩
    · intro g h
      funext i
      cases i
      rw [Pi.add_apply,action,table (g*h),table g,table h,value_mul,map_add]
      rw [fromResidues_val b _ (d.char h).toAdd,smul_comm _ (d.char h).toAdd.val b,power_fixes killed]
    · intro g hg
      funext i
      cases i
      rw [table, d.unramified g hg]
      exact map_zero _
    · have eq : z = (fun g _ ↦ fromResidues b tors (d.char g).toAdd) := by
        funext g i
        cases i
        exact table g
      rw [eq]
      exact d.continuous_reading.comp (fun u _ ↦ fromResidues b tors u.toAdd)

/-- Evaluation at the mark recovers the complete arithmetic module for any coefficients.
The carry around the marked cycle requires annihilation by 289. -/
def exactReadingEquiv (d : Datum) (e : R →+* O) (t : O) (B : Type) [AddCommGroup B] [Module O B] :
    system d e t B ≃ₗ[O] ↥(Submodule.torsionBy O B t ⊓ Submodule.torsionBy O B (289:O)) where
  toFun z := ⟨z.val d.mark (),((mem_system d e t _).1 z.property).2.1,
    (Nat.cast_smul_eq_nsmul O 289 _).trans ((mem_system d e t _).1 z.property).2.2⟩
  invFun b := ⟨fun g _ ↦ weight d g • b.val,(mem_system d e t _).2 (by
    simp only [weight_mark,one_nsmul,forall_const]
    exact ⟨trivial,b.property.1,(Nat.cast_smul_eq_nsmul O 289 _).symm.trans b.property.2⟩)⟩
  left_inv z := Subtype.ext <| funext fun g ↦ funext fun i ↦ by
    cases i
    exact (((mem_system d e t _).1 z.property).1 g).symm
  right_inv b := Subtype.ext (by simp)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- When 289 already annihilates B, the measured coordinate need only be killed by t. -/
def readingEquiv (d : Datum) (e : R →+* O) (t : O) (B : Type) [AddCommGroup B] [Module O B]
    (tors : ∀ b : B, (289 : ℕ) • b = 0) : system d e t B ≃ₗ[O] Submodule.torsionBy O B t :=
  (exactReadingEquiv d e t B).trans (LinearEquiv.ofEq _ _ (inf_eq_left.2
    (fun b _ ↦ (Nat.cast_smul_eq_nsmul O 289 b).trans (tors b))))

end Hearthline.MarkedTwist
