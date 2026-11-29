import UniformizerRows
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Basic

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open NumberField Module IsDedekindDomain Valued New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField WithZero AdicCompletionExtension

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance baseAlgebra (s : Site) : Algebra ℚ s.Base :=
  HeightOneSpectrum.instAlgebraAdicCompletion ℤ ℚ s.basePlace

private theorem local_degrees (s : Site) (b : Bool) (j : Fin 3) :
    (namedPlace (s,b,j)).asIdeal.ramificationIdx ℤ=1 ∧
    (namedPlace (s,b,j)).asIdeal.inertiaDeg ℤ=1 := by
  let e := s.embedding (assignment b j)
  let m := s.localMap e
  have onto : Function.Surjective m := fun x ↦ ⟨algebraMap s.Base _ x,by
    exact (m.commutes x).trans (Algebra.algebraMap_self_apply _)⟩
  have dim : finrank s.Base (LocField (s.slot e).val)=1 :=
    (AlgEquiv.ofBijective m ⟨m.injective,onto⟩).toLinearEquiv.finrank_eq.trans (finrank_self _)
  have eq := s.basePlace.finrank_adicCompletion_of_finite (K:=ℚ) (L:=F) (s.slot e).val
  rw [dim] at eq
  constructor
  · apply Nat.dvd_one.1
    rw [eq]
    exact dvd_mul_right _ _
  · apply Nat.dvd_one.1
    rw [eq]
    exact dvd_mul_left _ _

theorem named_residue_size (s : Site) (b : Bool) (j : Fin 3) : (namedPlace (s,b,j)).q=s.q := by
  have eq := (namedPlace (s,b,j)).q_eq_pow_inertiaDeg (named_divides (s,b,j))
  simpa only [show (namedPlace (s,b,j)).asIdeal.inertiaDeg ℤ=1 from (local_degrees s b j).2,pow_one] using eq

private theorem rational_order (s : Site) :
    s.basePlace.valuation ℚ (s.q:ℚ) = WithZero.exp (-1) := by
  have base : s.basePlace.asIdeal=Ideal.span {(s.q:ℤ)} := by
    change (Ideal.span {(s.q : ℤ)}).map (Rat.IsIntegralClosure.intEquiv ℤ).symm = _
    rw [Ideal.map_span];simp
  have h := s.basePlace.intValuation_eq_exp_neg_of_span_singleton_eq_pow
    (show Ideal.span {(s.q:ℤ)}=s.basePlace.asIdeal^1 by rw [pow_one,base])
  change s.basePlace.valuation ℚ (algebraMap ℤ ℚ (s.q:ℤ)) = _
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact h

/-- At all twelve actual places the rational prime itself has local order one. -/
theorem rational_is_uniformizer (s : Site) (b : Bool) (j : Fin 3) :
    v (s.q : LocField (namedPlace (s,b,j))) = WithZero.exp (-1) := by
  let w := s.component (b,j)
  have eq := s.basePlace.valuation_liesOver F (K:=ℚ) w.val (s.q:ℚ)
  have er : w.val.asIdeal.ramificationIdx ℤ=1 := (local_degrees s b j).1
  rw [er,pow_one,rational_order,map_natCast] at eq
  change v (s.q : LocField w.val) = WithZero.exp (-1)
  rw [← map_natCast (algebraMap F (LocField w.val)) s.q,v_algebraMap_eq_valuation]
  exact eq.symm

/-- The actual local Artin symbol of the rational prime chooses an inverse
arithmetic Frobenius class in the decomposition group. -/
theorem chosen_frobenius (s : Site) (b : Bool) (i : Fin 3) :
    ∃ φ : character.ker, IsFrob (placeOver (namedPlace (s,b,i))) s.q φ ∧
      artinMap character.ker (rationalAt (s,b,i)) = (φ⁻¹ : character.ker) := by
  let w := namedPlace (s,b,i)
  let π : (LocField w)ˣ := Units.mk0 (s.q:LocField w) (Nat.cast_ne_zero.2 (Fact.out : Nat.Prime s.q).ne_zero)
  have hu : v π.val = WithZero.exp (-1) := rational_is_uniformizer s b i
  obtain ⟨g,hg,read⟩ := w.isPlaceOver_placeOver.exists_isFrob_localArtin_eq_inv (Γ:=character.ker) hu
  refine ⟨g.val,?_,?_⟩
  · simpa only [w,named_residue_size] using hg
  · have same : rationalAt (s,b,i) = locIdele w π := by
      apply congrArg (locIdele w)
      apply Units.ext
      exact map_natCast (algebraMap F (LocField w)) s.q
    rw [same,artinMap_locIdele]
    exact w.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq (g:=g⁻¹) read

/-- For Frobenius lifts chosen by this rational uniformiser, the sum of the
arithmetic readings is minus the marked-idele row. -/
theorem arithmetic_frobenius_pair {A : Type*} [CommRing A]
    [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]
    (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ) (s : Site) (i : Fin 3) :
    ∃ p m : character.ker,
      IsFrob (placeOver (namedPlace (s,true,i))) s.q p ∧
      IsFrob (placeOver (namedPlace (s,false,i))) s.q m ∧
      (μ p).toAdd+(μ m).toAdd =
        -(((matrixRow s i).1:A)*Z t .first+((matrixRow s i).2:A)*W ξ t .first) := by
  obtain ⟨p,hp,ap⟩ := chosen_frobenius s true i
  obtain ⟨m,hm,am⟩ := chosen_frobenius s false i
  have marked : artinMap character.ker (markedIdele s i)=(p⁻¹*m⁻¹:character.ker) := by
    rw [markedIdele,map_mul,ap,am]
    rfl
  have row := global_uniformizer k ξ cubic t μ h s i _ marked
  rw [map_mul,map_inv,map_inv,toAdd_mul,toAdd_inv,toAdd_inv] at row
  exact ⟨p,m,hp,hm,by linear_combination -row⟩

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
