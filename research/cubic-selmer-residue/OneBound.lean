import ChangeOfField

noncomputable section

namespace New.Selmer.DatumAudit

open Module Submodule IsLocalRing IsDiscreteValuationRing Finset MvPolynomial
open scoped Classical NNReal ENNReal

variable {p : ℕ} [ThePrime p] {O : CoeffRing p} {E n σ : Type} [Field E] [EmbeddedNumberField E]
  [Fintype n] [DecidableEq n] [Fintype σ] {N : ℕ}
  (lam : σ → Gal(Ω/E) →* Multiplicative (ZMod (p^N))) (ρ : Gal(Ω/E) →* Matrix n n O.val)
  (S : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix n n O.val))

/-- The residue of any unital map from the coefficient DVR to a field of characteristic p
factors through its unique residue field. -/
theorem kernel_at_p {K : Type} [Field K] [CharP K p] (f : O.val →+* K) :
    RingHom.ker f = IsLocalRing.maximalIdeal O.val := by
  apply IsLocalRing.eq_maximalIdeal
  apply (RingHom.ker_isPrime f).isMaximal
  intro bot
  have h : (p : O.val) ∈ RingHom.ker f := by
    change f (p : O.val) = 0
    rw [map_natCast]
    exact (CharP.cast_eq_zero_iff K p p).2 dvd_rfl
  rw [bot, Ideal.mem_bot] at h
  exact (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero) h

/-- One untwisted residual computation kills the actual point modules, for every permitted
DVR, coefficient map, point and precision. -/
theorem bounds_one_of_residue (M : ℕ)
    (hzero : selmerModule ρ S L (ResidueField O.val) = ⊥) :
    BoundsSelmer p M lam ρ S L 1 := by
  intro A _ _ _ e x
  have hp : p.Prime := Fact.out
  by_cases unit : IsUnit (p : A)
  · let : Subsingleton (QuotSpan ((p : A)^M)) :=
      Ideal.Quotient.subsingleton_iff.2 (Ideal.span_singleton_eq_top.2 (unit.pow M))
    have hz : length A (selmerAtPoint p M lam ρ S L e x) = 0 := Module.length_eq_zero
    exact hz.trans_le zero_le
  · let k := ResidueField A
    have hp0 : (p : k) = 0 := by
      rw [← map_natCast (residue A), residue_eq_zero_iff]
      exact (mem_maximalIdeal _).2 unit
    let : CharP k p := (CharP.charP_iff_prime_eq_zero hp).2 hp0
    let f : O.val →+* k := (residue A).comp e
    let emb : ResidueField O.val →+* k := Ideal.Quotient.lift _ f
      (fun a ha ↦ show a ∈ RingHom.ker f from (kernel_at_p f).symm ▸ ha)
    let : Algebra (ResidueField O.val) k := emb.toAlgebra
    have compat (a : O.val) : f a = algebraMap (ResidueField O.val) k ((residue O.val) a) := rfl
    have hb : selmerModule (fun g ↦ (ρ g).map (residue O.val)) S (mapRel (residue O.val) '' L)
        (ResidueField O.val) = ⊥ := by
      apply eq_bot_iff.2
      intro z hz
      have h := (membership_over_field ρ S L z).2 hz
      rwa [hzero] at h
    have hk := field_change_zero (residue O.val) f compat ρ S L hb
    have hplain : selmerModule (fun g ↦ (ρ g).map e) S (mapRel e '' L) k = ⊥ := by
      apply eq_bot_iff.2
      intro z hz
      have h := (membership_over_field (fun g ↦ (ρ g).map e) S (mapRel e '' L) z).1 hz
      change z ∈ selmerModule (fun g ↦ ((ρ g).map e).map (residue A)) S
        (mapRel (residue A) '' (mapRel e '' L)) k at h
      have mats : (fun g ↦ ((ρ g).map e).map (residue A)) = (fun g ↦ (ρ g).map f) := by ext; rfl
      rw [mats, Set.image_image] at h
      simp only [mapRel_compose] at h
      change z ∈ selmerModule (fun g ↦ (ρ g).map f) S (mapRel f '' L) k at h
      rwa [hk] at h
    have ha : (p : A)^M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)
    have vanishes := (all_precisions_zero lam e ρ S (mapRel e '' L) hplain x ha).1
    exact vanishes.trans_le zero_le

/-- For positive precision the constant polynomial one is a universal bound exactly when
the single untwisted Selmer module over the source residue field is zero. -/
theorem bounds_one_iff (M : ℕ) (hM : 0 < M) :
    BoundsSelmer p M lam ρ S L 1 ↔ selmerModule ρ S L (ResidueField O.val) = ⊥ := by
  constructor
  · intro all
    have h := all O.val (RingHom.id _) (fun _ ↦ 0)
    have action : pointTwist lam (fun _ ↦ (0 : O.val)) (RingHom.id _) ρ = ρ := by
      funext g
      have w : (eval (fun _ ↦ (0 : O.val)) (universalChar lam g)) = 1 := by
        rw [eval_universalChar]
        simp
      rw [pointTwist,w,one_smul]
      ext i j
      rfl
    have rows : mapRel (RingHom.id O.val) '' L = L := by simp [mapRel.eq_def]
    have hlen : length O.val (selmerModule ρ S L (QuotSpan ((p : O.val)^M))) = 0 := by
      unfold selmerAtPoint at h
      rw [action,rows] at h
      simpa [nonpos_iff_eq_zero] using h
    have hpos : 0 < addVal O.val ((p : O.val)^M) := by
      apply lt_of_le_of_ne zero_le
      intro heq
      have hn : O.normLength (addVal O.val ((p : O.val)^M)) = M := by simp
      have zero : (0 : ℝ≥0∞) = M := by simpa only [← heq, map_zero] using hn
      exact (Nat.cast_ne_zero.2 hM.ne' : (M : ℝ≥0∞) ≠ 0) zero.symm
    have ha : (p : O.val)^M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    have hd := (length_selmerModule_divisibleQuot_le ρ S L ha (hlen.trans_lt hpos)).trans_eq hlen
    obtain ⟨π,hπ⟩ := exists_irreducible O.val
    have hr := (length_selmerModule_le_divisibleQuot ρ S L hπ.ne_zero).trans hd
    change length O.val (selmerModule ρ S L (O.val ⧸ Ideal.span {π})) ≤ 0 at hr
    rw [← hπ.maximalIdeal_eq] at hr
    have hz : length O.val (selmerModule ρ S L (ResidueField O.val)) = 0 := nonpos_iff_eq_zero.1 hr
    let := Module.length_eq_zero_iff.1 hz
    exact eq_bot_iff.2 fun z h ↦ congrArg Subtype.val (Subsingleton.elim (⟨z,h⟩ : selmerModule ρ S L _) 0)
  · exact bounds_one_of_residue lam ρ S L M

end New.Selmer.DatumAudit
