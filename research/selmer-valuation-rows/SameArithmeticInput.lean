import IntegralOrder
import LossOfOneReading

noncomputable section
open New New.Selmer Matrix.Module Hearthline.ArithmeticGap Hearthline.ThickPoint
open Hearthline.ValuationRows Hearthline.SelmerObservation Hearthline.NormalObservers
open Hearthline.CyclicProbe Hearthline.LossOfOneReading

namespace Hearthline.SameArithmeticInput

/-- One ring map, used for both row sets. -/
def orderPoint : Poly →+* IntegralOrder.order :=
  MvPolynomial.eval₂Hom (Int.castRingHom _) ![IntegralOrder.e,IntegralOrder.f]

@[simp] theorem orderPoint_x : orderPoint X₀ = IntegralOrder.e := by simp [orderPoint,X₀]
@[simp] theorem orderPoint_y : orderPoint X₁ = IntegralOrder.f := by simp [orderPoint,X₁]

abbrev atLarge {R : Type} [CommRing R] (ev : Poly →+* R) (σ : G) :=
  selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit R)) places
    (mapRel ev '' original σ) (QuotSpan (17:R))
abbrev atSmall {R : Type} [CommRing R] (ev : Poly →+* R) (σ : G) :=
  selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit R)) places
    (mapRel ev '' augmented σ) (QuotSpan (17:R))

/-- A unit reading distinguishes the two sets exactly when both mapped squares are
divisible by 17 but the mixed term is not. The Galois probe is chosen beforehand. -/
theorem witness_at {σ : G} (u : G → ZMod 17) (lc : IsLocallyConstant u)
    (add : ∀ g h, u (g*h) = u g + u h) (unr : ∀ g ∈ inertiaAbove placesᶜ, u g = 0) (one : u σ = 1)
    {R : Type} [CommRing R] (ev : Poly →+* R) (left : (17:R) ∣ ev X₀*ev X₀)
    (right : (17:R) ∣ ev X₁*ev X₁) (fail : ¬(17:R) ∣ ev X₀*ev X₁) :
    ∃ c ∈ atLarge ev σ, c σ () = 1 ∧ c ∉ atSmall ev σ := by
  let B := QuotSpan (17:R)
  have tors (b : B) : (17:ℕ) • b = 0 :=
    nsmul_quot_eq_zero (ℓ := 17) (M := 1) (by simp) b
  let c (g : G) (_ : Unit) : B := residues 17 1 (tors 1) (u g)
  have hit : c σ () = 1 := by rw [show c σ () = residues 17 1 (tors 1) (u σ) from rfl, one, residues_one]
  refine ⟨c, ?_, hit, ?_⟩
  · change c ∈ selmerModule _ _ _ _
    rw [original, map_ends]
    refine mem_selmerModule_iff.2 ⟨?_,?_,(ends_test _ _ _ _).2 ?_,?_⟩
    · intro g h
      funext i
      simp [c, add g h]
    · intro g hg
      funext i
      simp [c, unr g hg]
    · rw [hit, smul_quotient_one, smul_quotient_one]
      exact ⟨(Ideal.Quotient.eq_zero_iff_dvd _ _).2 left,(Ideal.Quotient.eq_zero_iff_dvd _ _).2 right⟩
    · exact lc.comp fun a _ ↦ residues 17 1 (tors 1) a
  · intro h
    change c ∈ selmerModule _ _ _ _ at h
    rw [augmented, map_middle] at h
    have mixed := ((middle_test _ _ _ _).1 (mem_selmerModule_iff.1 h).2.2.1).1
    rw [hit, smul_quotient_one] at mixed
    exact fail ((Ideal.Quotient.eq_zero_iff_dvd _ _).1 mixed)

abbrev noChars : Empty → G →* Multiplicative (ZMod 17) := Empty.elim
abbrev noPoint {R : Type} : Empty → R := Empty.elim

theorem untwisted_point_ne {R : Type} [CommRing R] (ev : Poly →+* R) (σ : G)
    (h : atLarge ev σ ≠ atSmall ev σ) :
    selmerAtPoint 17 1 noChars (fun _ ↦ (1 : Matrix Unit Unit Poly)) places (original σ) ev noPoint ≠
      selmerAtPoint 17 1 noChars (fun _ ↦ (1 : Matrix Unit Unit Poly)) places (augmented σ) ev noPoint := by
  have trivial : pointTwist noChars (noPoint : Empty → R) ev (fun _ : G ↦ (1 : Matrix Unit Unit Poly)) =
      fun _ : G ↦ (1 : Matrix Unit Unit R) := by
    funext g
    simp [pointTwist, universalChar, Finset.univ_eq_empty]
  unfold selmerAtPoint
  rw [trivial]
  let test (a : R) := selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit R)) places
      (mapRel ev '' original σ) (QuotSpan a) ≠
    selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit R)) places
      (mapRel ev '' augmented σ) (QuotSpan a)
  change test ((↑(17 : ℕ) : R) ^ 1)
  have scalar : ((↑(17 : ℕ) : R) ^ 1) = (17 : R) := by norm_num
  exact (congrArg test scalar).mpr h

/-- Both counterexamples use a single Galois element and the same two polynomial relation
sets. The integral-domain counterexample is already at a genuine OneSystem point. -/
theorem same_input :
    ∃ σ : G,
      (∀ (O : Type) [CommRing O] [PreValuationRing O] (ev : Poly →+* O)
        (B : Type) [AddCommGroup B] [Module O B],
        selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit O)) places (mapRel ev '' augmented σ) B =
        selmerModule (fun _ : G ↦ (1 : Matrix Unit Unit O)) places (mapRel ev '' original σ) B) ∧
      Nonempty ((large σ ⧸ ((small σ).submoduleOf (large σ)).toAddSubgroup) ≃+ ZMod 17) ∧
      (selmerAtPoint 17 1 noChars (fun _ ↦ (1 : Matrix Unit Unit Poly)) places (original σ) orderPoint noPoint ≠
       selmerAtPoint 17 1 noChars (fun _ ↦ (1 : Matrix Unit Unit Poly)) places (augmented σ) orderPoint noPoint) := by
  obtain ⟨u, lc, add, unr, σ, hit⟩ := exists_arithmetic_reading
  obtain ⟨z,hz,one,_⟩ := witness_at u lc add unr hit point
    (by simp [thick_identities.1]) (by simp [thick_identities.2.1])
    (by simpa using fun h ↦ mixed_ne_mod_seventeen ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 h))
  obtain ⟨w,hw,_,miss⟩ := witness_at u lc add unr hit orderPoint
    (by simpa using IntegralOrder.square_payments.1) (by simpa using IntegralOrder.square_payments.2)
    (by simpa using IntegralOrder.mixed_unpaid)
  exact ⟨σ,fun O _ _ ev B _ _ ↦ all_valuation_points σ O ev _ B,
    exact_loss_at σ hz one, untwisted_point_ne _ _ (fun eq ↦ miss (eq ▸ hw))⟩

end Hearthline.SameArithmeticInput
