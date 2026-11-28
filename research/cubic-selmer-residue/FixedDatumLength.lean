import OneBound
import New.Congruences.Selmer.GeneralTheorem

noncomputable section

namespace New.Selmer.DatumAudit

open Filter Module Submodule IsLocalRing IsDiscreteValuationRing Matrix.Module
open scoped Classical NNReal ENNReal

variable {p : ℕ} [ThePrime p] {O : CoeffRing p} {E n σ : Type} [Field E] [EmbeddedNumberField E]
  [NumberField.IsCMField E] [Fintype n] [DecidableEq n] [Fintype σ] {N : ℕ}
  {S₀ : Finset (FinPlace E)} {g₀ : Gal(Ω/E)}
  (T : SelmerDatum p S₀ g₀ O.val n) (Q : Finset (FinPlace E))
  (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod (p^N)))

/-- The residual Selmer group before any root assignment, on the full fixed ramification set. -/
def residueZero : Prop := selmerModule T.ρ (unionWithConj T.places Q) T.classRelations (ResidueField O.val) = ⊥

theorem twisted_zero_of_residue (z : σ → intQpBar p) (hz : ∀ i, (z i : PadicAlgCl p) ^ p ^ N = 1)
    (res : residueZero T Q) :
    T.TwistedLengthLe Q (pointChar lam (fun i ↦ (z i : PadicAlgCl p)) hz) 0 := by
  have poly := bounds_one_of_residue lam T.ρ (unionWithConj T.places Q) T.classRelations 1 res
  have h := T.twistedLengthLe_pointChar (J := Q) (M := 1) poly z hz (by simp [ellVal])
  simpa [ellVal] using h

theorem coeff_residue_characteristic (A : CoeffRing p) : CharP (ResidueField A.val) p := by
  apply (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2
  rw [← map_natCast (residue A.val), residue_eq_zero_iff]
  apply (mem_maximalIdeal _).2
  intro unit
  have h : A.normLength (addVal A.val ((p : A.val)^1)) = (1 : ℕ) := by simp
  simp [addVal_eq_zero_iff.2 unit] at h

/-- The normalised length is zero exactly at zero. One unit of length is the positive
valuation of a uniformiser: zero valuation would make the uniformiser divide one. -/
private theorem normLength_reflect_zero {A : CoeffRing p} {n : ℕ∞} (h : A.normLength n = 0) : n = 0 := by
  by_contra hn
  have hone : 1 ≤ n := by
    by_contra! small
    exact hn (by simpa using small)
  have zero : A.normLength 1 = 0 := nonpos_iff_eq_zero.1 ((CoeffRing.normLength_mono hone).trans_eq h)
  have vzero : ellVal A.uniformizer.val = 0 := by
    rw [← A.normLength_addVal A.uniformizer, addVal_uniformizer A.irreducible_uniformizer, zero]
  exact A.irreducible_uniformizer.not_isUnit (isUnit_iff_dvd_one.2
    (CoeffRing.dvd_iff_ellVal_le.2 (vzero.trans_le zero_le)))

/-- A zero normalized length for one honest p-primary twist forces residual vanishing already
over the source field. This tests the eventual coefficient-ring quantifier in TwistedLengthLe. -/
theorem residue_of_twisted_zero {ψ : Gal(Ω/E) →* PadicAlgCl p}
    (hpψ : ∀ g, ψ g ^ p ^ N = 1) (zero : T.TwistedLengthLe Q ψ 0) : residueZero T Q := by
  obtain ⟨A, hO, ψ', he, hlen⟩ := zero.exists
  let e := (Subalgebra.inclusion hO).toRingHom
  let f := (residue A.val).comp e
  let k := ResidueField A.val
  let : CharP k p := coeff_residue_characteristic A
  let emb : ResidueField O.val →+* k := Ideal.Quotient.lift _ f
    (fun a ha ↦ show a ∈ RingHom.ker f from (kernel_at_p f).symm ▸ ha)
  have coincide (g : Gal(Ω/E)) : (residue A.val) (ψ' g) = 1 := by
    have hp' : ψ' g ^ p ^ N = 1 := Subtype.ext (by simpa [he] using hpψ g)
    have hnil : ((residue A.val) (ψ' g) - 1) ^ (p^N) = 0 := by
      rw [sub_pow_char_pow, ← map_pow, hp', map_one, one_pow, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_pow_eq_zero hnil)
  have hdiv : T.divisibleLength Q e ψ' = 0 := normLength_reflect_zero (nonpos_iff_eq_zero.1 hlen)
  obtain ⟨π,hπ⟩ := exists_irreducible A.val
  let S := unionWithConj T.places Q
  let L := T.classRelations
  let act := twistRep e ψ' T.ρ
  have hsmall := length_selmerModule_le_divisibleQuot act S (mapRel e '' L) hπ.ne_zero
  change _ ≤ T.divisibleLength Q e ψ' at hsmall
  rw [hdiv] at hsmall
  change length A.val (selmerModule act S (mapRel e '' L) (A.val ⧸ Ideal.span {π})) ≤ 0 at hsmall
  rw [← hπ.maximalIdeal_eq] at hsmall
  have hlenk : length A.val (selmerModule act S (mapRel e '' L) k) = 0 := nonpos_iff_eq_zero.1 hsmall
  let _ := Module.length_eq_zero_iff.1 hlenk
  have botA : selmerModule (fun g ↦ (T.ρ g).map f) S (mapRel f '' L) k = ⊥ := by
    have mats (g : Gal(Ω/E)) : (act g).map (residue A.val) = (T.ρ g).map f := by
      ext i j
      simp [act,twistRep,f,coincide]
    apply eq_bot_iff.2
    intro c h
    have hh : c ∈ selmerModule (fun g ↦ (act g).map (residue A.val)) S
        (mapRel (residue A.val) '' (mapRel e '' L)) k := by
      simp only [mats, Set.image_image, mapRel_compose]
      exact h
    have lower := (membership_over_field act S (mapRel e '' L) c).2 hh
    exact congrArg Subtype.val (Subsingleton.elim (⟨c,lower⟩ : selmerModule act S (mapRel e '' L) k) 0)
  have base := field_change_reflect_zero emb (residue O.val) f (fun _ ↦ rfl) T.ρ S L botA
  apply eq_bot_iff.2
  intro c hc
  have hx := (membership_over_field T.ρ S L c).1 hc
  change c ∈ selmerModule (fun g ↦ (T.ρ g).map (residue O.val)) S
    (mapRel (residue O.val) '' L) (ResidueField O.val) at hx
  rwa [base] at hx

theorem twisted_zero_iff (z : σ → intQpBar p) (hz : ∀ i, (z i : PadicAlgCl p) ^ p ^ N = 1) :
    T.TwistedLengthLe Q (pointChar lam (fun i ↦ (z i : PadicAlgCl p)) hz) 0 ↔ residueZero T Q := by
  constructor
  · apply residue_of_twisted_zero (N := N) T Q
    intro g
    simp [pointChar_apply, ← Finset.prod_pow, pow_right_comm, hz]
  · exact twisted_zero_of_residue T Q lam z hz

end New.Selmer.DatumAudit
