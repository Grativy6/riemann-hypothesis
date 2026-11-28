import CyclotomicReading

noncomputable section
open New New.Selmer IsDiscreteValuationRing IsLocalRing Module
open Hearthline.CyclicDatum Hearthline.MarkedTwist Hearthline.ScalarLength Hearthline.FiniteBoard
open Hearthline.SharpAtPoints Hearthline.RootPoints

namespace Hearthline.AllRootTargets

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
variable {O : Type} [CommRing O] [DVR O] [CharZero O]

omit [CharZero O] in
/-- If the image of 17 is a unit, reduction to the residue field still sees the entire
source ring. Every nonzero 17-adic integer is a unit times a power of 17. -/
private theorem faithful_residue (e : D →+* O) (unit : IsUnit (17:O)) :
    Function.Injective ((residue O).comp e) := by
  let f := (residue O).comp e
  have live : f (17:D) ≠ 0 := by
    simpa only [f,RingHom.comp_apply,map_ofNat] using (residue_ne_zero_iff_isUnit _).2 unit
  apply (injective_iff_map_eq_zero _).2
  intro z hz
  by_contra hn
  have hp : Irreducible (17:D) := by simpa using (PadicInt.prime_p (p := 17)).irreducible
  obtain ⟨m,w,hz'⟩ := eq_unit_mul_pow_irreducible hn hp
  change f z = 0 at hz
  rw [hz',map_mul,map_pow] at hz
  exact (mul_ne_zero (w.isUnit.map f).ne_zero (pow_ne_zero m live)) hz

omit [CharZero O] in
private theorem unit_shift (e : D →+* O) (unit : IsUnit (17:O)) (t : O)
    (k : ℕ) (root : (1+t)^(17^k) = 1) : IsUnit (t+289) := by
  apply (residue_ne_zero_iff_isUnit _).1
  intro h
  let f := (residue O).comp e
  have same : residue O (1+t) = f (-288:D) := by
    change residue O (1+t) = ((residue O).comp e) (-288:D)
    simp only [map_add,map_one,map_neg,map_ofNat] at h ⊢
    linear_combination h
  have eq : f ((-288:D)^(17^k)) = f 1 := by
    rw [map_pow,← same,← map_pow,root,map_one,map_one]
  have impossible : (-288:ℤ)^(17^k) = 1 := by exact_mod_cast faithful_residue e unit eq
  have odd : Odd (17^k) := (show Odd (17:ℕ) from ⟨8,rfl⟩).pow
  rw [odd.neg_pow] at impossible
  have pos : (0:ℤ) < 288^(17^k) := pow_pos (by decide) _
  omega

/-- One polynomial is a global upper bound on all the project's permitted targets. -/
theorem bounds_root_polynomial (d : Datum) :
    BoundsSelmer 17 2 (fun _ : Unit ↦ d.char) (1 : G →* Matrix Unit Unit D) places (relations D d)
      (MvPolynomial.X () + MvPolynomial.C 289) := by
  intro O _ _ _ e x
  have shape : x = fun _ ↦ x () := funext fun i ↦ by cases i; rfl
  rw [shape]
  change length O (selmerAtPoint 17 2 (fun _ : Unit ↦ d.char) (fun _ : G ↦ (1 : Matrix Unit Unit D))
    places (relations D d) e (fun _ ↦ x ())) ≤ _
  rw [selmer_length d e _ 2 (by decide), show (17:O)^2=289 by norm_num, min_comm]
  have numeral : MvPolynomial.eval₂ e (fun _ : Unit ↦ x ()) (289 : MvPolynomial Unit D) = 289 :=
    map_ofNat (MvPolynomial.eval₂Hom e (fun _ : Unit ↦ x ())) 289
  simpa only [MvPolynomial.eval₂_add,MvPolynomial.eval₂_X,MvPolynomial.eval₂_C,map_ofNat,numeral] using
    (addVal_add (R := O) (a := x ()) (b := 289))

/-- On every characteristic-zero DVR receiving the 17-adic coefficient ring, T+289
attains the exact arithmetic length at every 17-power root point. -/
theorem sharp_at_every_root (d : Datum) (e : D →+* O) (t : O) (k : ℕ)
    (root : (1+t)^(17^k) = 1) :
    length O (selmerAtPoint 17 2 (fun _ : Unit ↦ d.char) (fun _ : G ↦ (1 : Matrix Unit Unit D))
      places (relations D d) e (fun _ ↦ t)) = addVal O (t+289) := by
  rw [selmer_length d e _ 2 (by decide),show (17:O)^2=289 by norm_num]
  by_cases unit : IsUnit (17:O)
  · have ua : IsUnit (289:O) := by simpa only [show (17:O)^2=289 by norm_num] using unit.pow 2
    simp [addVal_eq_zero_iff.2 ua,addVal_eq_zero_iff.2 (unit_shift e unit t k root)]
  · simpa only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,reading] using
      ((sharp_on_roots unit).2 t ⟨k,root⟩).symm

end Hearthline.AllRootTargets
