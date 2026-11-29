import CubicProbe
import ThreePointBound
import TauCeti.RingTheory.DiscreteValuationRing.AdjoinRoot
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.Minpoly.Field

noncomputable section

namespace New.Selmer.CriticalDepth

open Polynomial IsLocalRing Module
open scoped Classical

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

def secondPoly (R : Type) [CommRing R] : R[X] := X^2+X+1
def thirdPoly (R : Type) [CommRing R] : R[X] := X^3+C 2*X+C 2

private theorem second_degree (R : Type) [CommRing R] [Nontrivial R] : (secondPoly R).natDegree=2 := by
  unfold secondPoly
  compute_degree
  norm_num
private theorem third_degree (R : Type) [CommRing R] [Nontrivial R] : (thirdPoly R).natDegree=3 := by
  unfold thirdPoly
  compute_degree
  all_goals norm_num
private theorem second_monic (R : Type) [CommRing R] [Nontrivial R] : (secondPoly R).Monic := by
  unfold secondPoly;monicity!
private theorem third_monic (R : Type) [CommRing R] [Nontrivial R] : (thirdPoly R).Monic := by
  unfold thirdPoly;monicity!

private theorem third_irreducible : Irreducible (thirdPoly (ZMod 17)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [third_degree];decide
  · intro x hx
    have bad : ∀ a : ZMod 17, a^3+2*a+2 ≠ 0 := by decide
    exact bad x (by simpa [IsRoot.def,thirdPoly,eval_add,eval_pow,eval_mul,map_ofNat] using hx)

private theorem quadratic_reduction : Irreducible ((secondPoly ℤ_[17]).map (residue ℤ_[17])) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(second_monic _).natDegree_map,second_degree];decide
  · intro x hx
    have eq : x^2+x+1=0 := by
      simpa [IsRoot.def,secondPoly,eval_add,eval_pow] using hx
    have no : ∀ x : ZMod 17, x^2+x+1≠0 := by decide
    exact no _ (by simpa using congrArg (PadicInt.residueField (p:=17)) eq)

/-- The quadratic 17-adic integer ring of the cubic-character datum, presented by its
primitive cube root. -/
abbrev SourceRing := AdjoinRoot (secondPoly ℤ_[17])

instance source_domain : IsDomain SourceRing := (second_monic _).isDomain_adjoinRoot quadratic_reduction
instance source_discrete : IsDiscreteValuationRing SourceRing :=
  (second_monic _).isDiscreteValuationRing_adjoinRoot quadratic_reduction
instance source_dvr : DVR SourceRing where
instance source_char_zero : CharZero SourceRing := by
  let h := (second_monic ℤ_[17]).free_adjoinRoot
  exact charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective ℤ_[17] SourceRing)

theorem source_residue_card : Nat.card (ResidueField SourceRing)=289 := by
  let S := ℤ_[17]
  let I := IsLocalRing.maximalIdeal S
  let f := secondPoly S
  have maxeq := AdjoinRoot.maximalIdeal_eq_map quadratic_reduction
  let eq := (Ideal.quotEquivOfEq maxeq).trans (AdjoinRoot.quotEquivQuotMap f I).toRingEquiv
  have size := Nat.card_congr eq.toEquiv
  change Nat.card (ResidueField SourceRing) = Nat.card (AdjoinRoot (f.map (residue S))) at size
  let basis := (AdjoinRoot.powerBasis' ((second_monic _).map (residue S))).basis
  have smaller : Nat.card (ResidueField S)=17 :=
    (Nat.card_congr (PadicInt.residueField (p:=17)).toEquiv).trans (by simp)
  rw [size,Nat.card_congr basis.equivFun.toEquiv,Nat.card_fun,Nat.card_fin,smaller]
  simp [AdjoinRoot.powerBasis',second_degree,(second_monic S).natDegree_map]

instance source_residue_char : CharP (ResidueField SourceRing) 17 := by
  apply (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 17)).2
  rw [← map_natCast (residue SourceRing),residue_eq_zero_iff,AdjoinRoot.maximalIdeal_eq_map quadratic_reduction]
  have base : (17 : ℤ_[17]) ∈ IsLocalRing.maximalIdeal ℤ_[17] := by
    rw [PadicInt.maximalIdeal_eq_span_p];exact Ideal.mem_span_singleton_self _
  simpa only [map_ofNat,Nat.cast_ofNat] using Ideal.mem_map_of_mem (algebraMap ℤ_[17] SourceRing) base

/-- A cubic over the prime field has no root in a quadratic residue field: a root would
have minimal polynomial of degree three in a vector space of dimension two. -/
theorem cubic_reduction {R : Type} [CommRing R] [DVR R] [CharP (ResidueField R) 17]
    (card : Nat.card (ResidueField R)=289) : Irreducible ((thirdPoly R).map (residue R)) := by
  let K := ResidueField R
  let e := ZMod.castHom (dvd_refl 17) K
  let : Algebra (ZMod 17) K := e.toAlgebra
  let : Finite K := Nat.finite_of_card_ne_zero (card ▸ (by decide : 289≠0))
  have dim : finrank (ZMod 17) K=2 := by
    apply Nat.pow_right_injective (a := 17) (by decide)
    have hc := Module.natCard_eq_pow_finrank (K:=ZMod 17) (V:=K)
    rw [card,Nat.card_zmod] at hc
    exact hc.symm
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [(third_monic _).natDegree_map,third_degree];decide
  · intro x hx
    have zero : aeval x (thirdPoly (ZMod 17))=0 := by
      simpa [IsRoot.def,thirdPoly,eval_add,eval_pow,eval_mul,map_ofNat] using hx
    have eq := minpoly.eq_of_irreducible_of_monic third_irreducible zero (third_monic _)
    have bound := minpoly.natDegree_le (A:=ZMod 17) (B:=K) x
    rw [←eq,third_degree,dim] at bound
    omega

abbrev ProbeRing := AdjoinRoot (thirdPoly SourceRing)
abbrev probe := AdjoinRoot.root (thirdPoly SourceRing)

instance probe_domain : IsDomain ProbeRing := (third_monic _).isDomain_adjoinRoot (cubic_reduction source_residue_card)
instance probe_dvr : DVR ProbeRing := by
  let : IsDiscreteValuationRing ProbeRing := (third_monic _).isDiscreteValuationRing_adjoinRoot
    (cubic_reduction source_residue_card)
  exact {}
instance probe_zero : CharZero ProbeRing := by
  let _ := (third_monic SourceRing).free_adjoinRoot
  exact charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective SourceRing ProbeRing)

/-- One evaluation in a constructed characteristic-zero DVR is equivalent to the three
source-ring divisibility tests. -/
theorem concrete_one_point {q : SourceRing} (hq : q≠0) (P : Plane SourceRing) :
    threeReadings q P ↔ (algebraMap SourceRing ProbeRing q)^2 ∣ MvPolynomial.eval₂
      (algebraMap SourceRing ProbeRing) ![algebraMap SourceRing ProbeRing q*probe,
        algebraMap SourceRing ProbeRing q*probe^2] P := by
  let pb := AdjoinRoot.powerBasis' (third_monic SourceRing)
  have hd : pb.dim=3 := third_degree _
  let b := pb.basis.reindex (finCongr hd)
  have basis_val (i : Fin 3) : b i=probe^i.val := by
    rw [Basis.reindex_apply,pb.basis_eq_pow]
    rfl
  exact one_cubic_reading b (by simpa using basis_val 0) (by simpa using basis_val 1)
    (by simpa using basis_val 2) hq P

end New.Selmer.CriticalDepth
