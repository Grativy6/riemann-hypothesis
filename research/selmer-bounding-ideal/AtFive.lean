import LocalSplitting
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import Lib.ClassField.Global.ExistenceTheorem

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open NumberField Finset Subgroup Filter
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra
private local instance : Fact (((form E).map (algebraMap E Ω)).Splits) := ⟨IsAlgClosed.splits _⟩

open TauCeti.Multiquadratic in
theorem base_class_number : classNumber E=1 := by
  have odd : Odd 7 := by decide
  have disc : NumberField.discr E=oddPrimeDiscriminant 7 := by
    refine discr_adjoin_singleton_eq_primeDiscriminant (isPrimeDiscriminant_oddPrimeDiscriminant Fact.out odd)
      (x:=Complex.I*(Real.sqrt 7:ℂ)) ?_
    rw [primeDiscriminantRadicand_oddPrimeDiscriminant odd,oddPrimeDiscriminant_of_mod_four_eq_three Fact.out]
    simp [mul_pow,←Complex.ofReal_pow]
  apply TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants (QuadField.finrank_eq_two 7) (n:=7)
  · simpa only [oddPrimeDiscriminant_of_mod_four_eq_three (p:=7) Fact.out] using disc
  · simp

theorem unique_five {v w : FinPlace E} (hv : v ∈ placesDividing E 5) (hw : w ∈ placesDividing E 5) :
    v=w := by
  have chi : chiK 7 (5:ℕ) = -1 := by rw [chiK_eq_legendreSym];norm_num
  have order : v.q≠5 := fun eq ↦ ((QuadField.q_eq_iff_chiK_ne_neg_one v hv).1 eq) chi
  obtain ⟨u,places,types⟩ := QuadField.prime_inert_or_eq_mul v hv
  rcases types with ⟨rfl,-⟩ | ⟨bad,-⟩
  · exact ((places w).1 hw).elim Eq.symm Eq.symm
  · exact (order bad).elim

private abbrev C := Additive (rootsOfUnity 3 SourceRing)
private def logChar (g : Gal(Ω/E)) : C := Additive.ofMul (characterEquiv (Polynomial.Gal.restrict (form E) Ω g))

private theorem log_zero (g : Gal(Ω/E)) : logChar g=0 ↔ character g=1 := by
  constructor
  · intro eq
    exact congrArg (fun t : C ↦ (t.toMul.val.val : SourceRing)) eq
  · intro eq
    exact congrArg Additive.ofMul (Subtype.ext (Units.ext eq) :
      characterEquiv (Polynomial.Gal.restrict (form E) Ω g)=1)

private theorem log_lc : IsLocallyConstant logChar := by
  apply IsLocallyConstant.desc logChar (fun t : C ↦ (t.toMul.val.val : SourceRing)) locally_constant
  intro a b h
  exact congrArg Additive.ofMul (Subtype.ext (Units.ext h) : a.toMul = b.toMul)

/-- Some inertia element over 5 has nontrivial cubic character. Otherwise it would be
everywhere unramified and would factor through the trivial ideal class group of the base. -/
theorem ramified_at_five :
    ∃ v ∈ placesDividing E 5, ∃ γ ∈ inertiaGroup Gal(Ω/E) (placeOver v), character γ ≠ 1 := by
  by_contra! no
  have hom : OddPart.IsUnramifiedTorsionHom (∅ : Set (FinPlace E)) 3 logChar := {
    isLocallyConstant := log_lc
    map_mul := fun g h ↦ by change Additive.ofMul (characterEquiv (Polynomial.Gal.restrict _ _ (g*h))) = _;simp [logChar]
    nsmul_eq_zero := fun g ↦ by
      apply Additive.toMul.injective
      apply Subtype.ext
      exact (characterEquiv (Polynomial.Gal.restrict (form E) Ω g)).property
    unramified := by
      intro v _ g hg
      apply (log_zero g).2
      by_cases h : v ∈ placesDividing E 5
      · exact no v h g hg
      · exact unramified_away_five _ ((FinPlace.isPlaceOver_placeOver v).valuation_natCast_eq_one_iff.2 h) g hg }
  have empty : idelesPowAt (∅ : Set (FinPlace E)) 3=⊤ := by simp [idelesPowAt]
  obtain ⟨ι,_,points,n,-,divs,detect⟩ := OddPart.exists_detecting_points_hom (Gal(Ω/E)) (∅ : Set (FinPlace E)) 3 (by simp)
  rw [empty,Subgroup.index_top,mul_one,base_class_number] at divs
  have van : logChar=0 := (detect hom).2 fun i ↦ by
    have ni := Nat.dvd_one.1 ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans divs)
    simpa [ni] using (detect hom).1 i
  obtain ⟨g,hg⟩ := takes_xi
  exact (xi_primitive.ne_one (by decide)) (hg.symm.trans ((log_zero _).1 (congrFun van g)))

end New.Selmer.CriticalDepth.Seven
