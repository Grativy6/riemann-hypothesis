import New.Congruences.Selmer.OneSystem

noncomputable section
open New New.Selmer Matrix.Module MvPolynomial

namespace Hearthline.SameReducedPoint

/-- On any of the maintained systems, changing twist coordinates within their
congruence classes modulo the coefficient level gives literally equal Selmer modules. -/
theorem same_submodule {E R O n ι : Type} [Field E] [EmbeddedNumberField E]
    [CommRing R] [CommRing O] [Fintype n] [DecidableEq n] [Fintype ι]
    (ℓ M q : ℕ) (h : ι → Gal(Ω/E) →* Multiplicative (ZMod q)) (ρ : Gal(Ω/E) → Matrix n n R)
    (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n R)) (e : R →+* O) (x y : ι → O)
    (same : ∀ j, (ℓ^M : O) ∣ x j-y j) :
    selmerAtPoint ℓ M h ρ S L e x = selmerAtPoint ℓ M h ρ S L e y := by
  let a : O := (ℓ : O)^M
  let π := Ideal.Quotient.mk (Ideal.span {a})
  have coords (j : ι) : π (x j) = π (y j) := sub_eq_zero.1 <|
    (map_sub π _ _).symm.trans ((Ideal.Quotient.eq_zero_iff_dvd _ _).2 (same j))
  have mats (g : Gal(Ω/E)) : (pointTwist h x e ρ g).map π = (pointTwist h y e ρ g).map π := by
    ext i j
    simp [pointTwist,eval_universalChar,Matrix.map_apply,Matrix.smul_apply,coords]
  have act (g : Gal(Ω/E)) (v : n → QuotSpan a) : pointTwist h x e ρ g • v = pointTwist h y e ρ g • v :=
    (map_mk_smul _ v).symm.trans ((congrArg (fun A : Matrix n n (QuotSpan a) ↦ A • v) (mats g)).trans
      (map_mk_smul _ v))
  ext z
  simp only [selmerAtPoint,mem_selmerModule_iff,act]

end Hearthline.SameReducedPoint
