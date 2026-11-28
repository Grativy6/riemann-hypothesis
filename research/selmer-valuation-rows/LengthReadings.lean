import UnboundedRows
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section
open New New.Selmer Module MvPolynomial
open Hearthline.CyclicProbe Hearthline.ArithmeticGap Hearthline.SelmerObservation Hearthline.UnboundedRows

namespace Hearthline.LengthReadings

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
abbrev D := ℤ_[17]
abbrev B := QuotSpan (17 : D)
abbrev system (ev : Coeff →+* D) (σ : G) := measured ev σ Set.univ B

def zeroPoint : Coeff →+* D := eval₂Hom (Int.castRingHom D) (fun _ ↦ 0)
def oneAt (j : ℕ) : Coeff →+* D := eval₂Hom (Int.castRingHom D) (fun i ↦ if i = j then 1 else 0)

private def residue : B ≃+* ZMod 17 :=
  (Ideal.quotEquivOfEq (show Ideal.span {(17 : D)} = IsLocalRing.maximalIdeal D by
    simpa using (PadicInt.maximalIdeal_eq_span_p (p := 17)).symm)).trans (PadicInt.residueField (p := 17))

private theorem torsion (b : B) : (17:ℕ) • b = 0 :=
  nsmul_quot_eq_zero (ℓ := 17) (M := 1) (by simp) b

/-- Even though the coefficient ring has infinitely many variables, a fixed
specialized system is finite. It has a finite table of values in the residue field. -/
theorem finite_system (ev : Coeff →+* D) (σ : G) : Finite (system ev σ) := by
  let : Finite B := Finite.of_injective residue residue.injective
  obtain ⟨r,k,_,A,all⟩ := exists_matrix_selmerModule_equiv (fun _ : G ↦ (1 : Matrix Unit Unit Coeff))
    (⊤ : OpenSubgroup G) 17 (finite_natCast_mem 103) (rows σ Set.univ)
  obtain ⟨f⟩ := all D ev B torsion (by intro g hg b; simp)
  have act : (fun _ : G ↦ (1 : Matrix Unit Unit Coeff).map ev) =
      fun _ : G ↦ (1 : Matrix Unit Unit D) := funext fun _ ↦ Matrix.map_one ev ev.map_zero ev.map_one
  let V (a : G → Matrix Unit Unit D) := selmerModule a places (mapRel ev '' rows σ Set.univ) B
  have before : Finite ↥(V (fun _ : G ↦ (1 : Matrix Unit Unit Coeff).map ev)) :=
    Finite.of_injective f f.injective
  exact (congrArg (fun a ↦ Finite ↥(V a)) act).mp before

private theorem read_system (ev : Coeff →+* D) (σ : G) (z : G → Unit → B) :
    z ∈ system ev σ ↔ z ∈ family places σ (∅ : Set D) B ∧ ∀ i : ℕ, ev (X i) • z σ () = 0 := by
  rw [system,measured_eq]
  simp only [family,mem_selmerModule_iff,test_equations,Set.forall_mem_image,Set.mem_univ,
    Set.mem_empty_iff_false,false_implies,forall_const]
  tauto

/-- Changing just one previously unread variable imposes the condition z(σ)=0. -/
theorem live_row (j : ℕ) (σ : G) (z : G → Unit → B) :
    z ∈ system (oneAt j) σ ↔ z ∈ system zeroPoint σ ∧ z σ () = 0 := by
  rw [read_system,read_system]
  simp only [zeroPoint,oneAt,eval₂Hom_X',zero_smul,forall_const,and_true]
  constructor
  · rintro ⟨h, hh⟩
    exact ⟨h,by simpa using hh j⟩
  · rintro ⟨h,hz⟩
    exact ⟨h,fun i ↦ by rw [hz,smul_zero]⟩

/-- No fixed finite list of coefficient polynomials can determine the length at every
17-adic point for this one system. Even the full values of those polynomials agree. -/
theorem no_finite_length_readings :
    ∃ σ : G, ∀ F : Finset Coeff, ∃ j : ℕ, (∀ P ∈ F, oneAt j P = zeroPoint P) ∧
      length D (system (oneAt j) σ) < length D (system zeroPoint σ) := by
  classical
  obtain ⟨u, lc, add, unr, σ, hit⟩ := exists_arithmetic_reading
  refine ⟨σ, fun F ↦ ?_⟩
  let I := F.biUnion (fun P ↦ P.vars)
  let j := I.sup id + 1
  have outside : j ∉ I := fun h ↦ (Nat.not_succ_le_self (I.sup id)) (Finset.le_sup (f := id) h)
  refine ⟨j, ?_, ?_⟩
  · intro P hP
    apply eval₂Hom_congr' rfl _ rfl
    intro i hi _
    have ne : i ≠ j := fun eq ↦ outside (eq ▸ Finset.mem_biUnion.2 ⟨P,hP,hi⟩)
    simp [ne]
  · obtain ⟨z,hz,one⟩ := (possible_values u lc add unr hit (∅ : Set D) torsion (1 : B)).2 (by simp)
    have passes : z ∈ system zeroPoint σ := (read_system _ _ _).2 ⟨hz,by simp [zeroPoint]⟩
    have one_ne : (1 : B) ≠ 0 := fun h ↦ one_ne_zero (by simpa using congrArg residue h : (1 : ZMod 17) = 0)
    have strict : system (oneAt j) σ < system zeroPoint σ := by
      refine lt_of_le_of_ne (fun v hv ↦ ((live_row j σ v).1 hv).1) ?_
      intro eq
      exact one_ne (one.symm.trans ((live_row j σ z).1 (eq ▸ passes)).2)
    let := finite_system zeroPoint σ
    have bounded : Order.height (system zeroPoint σ) < ⊤ := by
      rw [← Module.length_submodule]
      exact Module.length_ne_top.lt_top
    rw [Module.length_submodule,Module.length_submodule]
    exact Order.height_strictMono strict ((Order.height_mono strict.le).trans_lt bounded)

abbrev characters : Empty → G →* Multiplicative (ZMod 17) := Empty.elim
abbrev coordinates : Empty → D := Empty.elim

def pointLength (σ : G) (ev : Coeff →+* D) :=
  length D (selmerAtPoint 17 1 characters (fun _ : G ↦ (1 : Matrix Unit Unit Coeff))
    places (rows σ Set.univ) ev coordinates)

private theorem point_length_eq (σ : G) (ev : Coeff →+* D) :
    pointLength σ ev = length D (system ev σ) := by
  have twist : pointTwist characters coordinates ev (fun _ : G ↦ (1 : Matrix Unit Unit Coeff)) =
      fun _ : G ↦ (1 : Matrix Unit Unit D) := by
    funext g
    simp [pointTwist, universalChar, Finset.univ_eq_empty, Matrix.map_one ev ev.map_zero ev.map_one]
  unfold pointLength selmerAtPoint
  rw [twist]
  let tested (a : D) := length D (selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit D)) places
    (mapRel ev '' rows σ Set.univ) (QuotSpan a))
  change tested ((↑(17 : ℕ) : D) ^ 1) = tested 17
  exact congrArg tested (by norm_num)

/-- The literal polynomial-valuation formula in OneSystem can require an infinite set
when the source coefficient ring is unrestricted. The twisting index is already empty
and a single target DVR suffices. -/
theorem no_finite_valuation_family :
    ∃ σ : G, ¬ ∃ F : Finset (MvPolynomial Empty Coeff), ∀ ev : Coeff →+* D,
      IsLeast ((fun P ↦ IsDiscreteValuationRing.addVal D (eval₂ ev coordinates P)) '' (F : Set _))
        (pointLength σ ev) := by
  classical
  obtain ⟨σ, all⟩ := no_finite_length_readings
  refine ⟨σ, ?_⟩
  rintro ⟨F,least⟩
  obtain ⟨j,agree,lt⟩ := all (F.image fun P ↦ constantCoeff P)
  have value (ev : Coeff →+* D) (P : MvPolynomial Empty Coeff) :
      eval₂ ev coordinates P = ev (constantCoeff P) :=
    eval₂Hom_eq_constantCoeff_of_vars ev (fun i _ ↦ Empty.elim i)
  have same : (fun P ↦ IsDiscreteValuationRing.addVal D (eval₂ (oneAt j) coordinates P)) '' (F : Set _) =
      (fun P ↦ IsDiscreteValuationRing.addVal D (eval₂ zeroPoint coordinates P)) '' (F : Set _) := by
    apply Set.image_congr
    intro P hP
    simp only [value]
    exact congrArg _ (agree (constantCoeff P) (Finset.mem_image_of_mem _ hP))
  have a := least (oneAt j)
  rw [same] at a
  have eq := a.unique (least zeroPoint)
  rw [point_length_eq,point_length_eq] at eq
  exact lt.ne eq

end Hearthline.LengthReadings
