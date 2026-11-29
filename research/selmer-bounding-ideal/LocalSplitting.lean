import SplittingCharacter

noncomputable section

namespace New.Selmer.CriticalDepth.Seven

open Polynomial IsLocalRing
open scoped Classical Pointwise NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩
private local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra
private local instance : Fact (((form E).map (algebraMap E Ω)).Splits) := ⟨IsAlgClosed.splits _⟩

abbrev Roots := (form E).rootSet Ω

theorem root_equation (r : Roots) : r.val^3-5*r.val-5=0 := by
  have h := (Polynomial.mem_rootSet.mp r.property).2
  simpa [form,cubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat] using h

def integralRoot (P : ClosurePlace) (r : Roots) : P := by
  have integral : IsIntegral P r.val := ⟨form P,monic _,by
    simpa [form,cubic,Cubic.toPoly,sub_eq_add_neg,map_ofNat] using root_equation r⟩
  exact ⟨r.val,by obtain ⟨t,ht⟩ := IsIntegrallyClosed.isIntegral_iff.1 integral;exact ht ▸ t.property⟩

def residueRoot (P : ClosurePlace) (r : Roots) := residue P (integralRoot P r)

theorem residueRoot_eq_of_close (P : ClosurePlace) {a b : Roots} (h : P.valuation (a.val-b.val)<1) :
    residueRoot P a = residueRoot P b := by
  apply sub_eq_zero.1
  change residue P (integralRoot P a)-residue P (integralRoot P b)=0
  rw [←map_sub,residue_eq_zero_iff]
  exact (P.valuation_lt_one_iff _).2 h

/-- If all roots had the same residue t, then 3t=0 and 3t²=−5 by the two Vieta
identities. These equations imply 5=0 in the residue field, in every characteristic. -/
theorem nonconstant_residues (P : ClosurePlace) (five : P.valuation (5:Ω)=1) :
    ¬ ∀ a b : Roots, residueRoot P a = residueRoot P b := by
  intro same
  let e := algebraMap E Ω
  obtain ⟨x,y,z,coeff⟩ := (Cubic.splits_iff_roots_eq_three (P:=cubic E) (φ:=e) one_ne_zero).1
    (IsAlgClosed.splits _)
  have roots : (form E).aroots Ω = {x,y,z} := by
    rw [aroots_def,form,←Cubic.map_roots]
    exact coeff
  let a : Roots := ⟨x,by simp [Roots,rootSet_def,roots]⟩
  let b : Roots := ⟨y,by simp [Roots,rootSet_def,roots]⟩
  let c : Roots := ⟨z,by simp [Roots,rootSet_def,roots]⟩
  have linear : integralRoot P a+integralRoot P b+integralRoot P c=0 := by
    apply Subtype.ext
    change x+y+z=0
    have eq := Cubic.b_eq_three_roots (P:=cubic E) one_ne_zero coeff
    simp [cubic,e] at eq
    linear_combination eq
  have pair : integralRoot P a*integralRoot P b + integralRoot P a*integralRoot P c +
      integralRoot P b*integralRoot P c=(-5:P) := by
    apply Subtype.ext
    change x*y+x*z+y*z=(-5:Ω)
    simpa [cubic,e,map_ofNat] using (Cubic.c_eq_three_roots (P:=cubic E) one_ne_zero coeff).symm
  have hl := congrArg (residue P) linear
  have hp := congrArg (residue P) pair
  simp only [map_add,map_mul,map_zero,map_neg,map_ofNat] at hl hp
  change residueRoot P a+residueRoot P b+residueRoot P c=0 at hl
  change residueRoot P a*residueRoot P b+residueRoot P a*residueRoot P c+residueRoot P b*residueRoot P c = -5 at hp
  rw [same b a,same c a] at hl hp
  have zero : (5 : ResidueField P)=0 := by linear_combination hp - residueRoot P a * hl
  have small : P.valuation (5:Ω)<1 := (P.valuation_lt_one_iff (5:P)).1
    ((residue_eq_zero_iff (5:P)).1 (by simpa only [map_ofNat] using zero))
  exact five.not_lt small

/-- Any nontrivial automorphism of the cyclic cubic quotient moves transitively through
the three roots. A nonconstant residue reading fixed at every root rules it out. -/
theorem character_one_of_preserved (P : ClosurePlace) (five : P.valuation (5:Ω)=1)
    (g : Gal(Ω/E)) (fixed : ∀ a : Roots,
      residueRoot P (Gal.restrict (form E) Ω g • a)=residueRoot P a) : character g=1 := by
  by_contra bad
  let σ := Gal.restrict (form E) Ω g
  have ne : σ≠1 := by
    intro e
    apply bad
    apply (kernel_iff_fixes_roots _).2
    intro a
    have eq := Gal.restrict_smul (p:=form E) g a
    change (σ • a).val = g a.val at eq
    simpa [e] using eq.symm
  let : MulAction.IsPretransitive (form E).Gal Roots := Gal.galAction_isPretransitive _ _ quadratic_irreducible
  apply nonconstant_residues P five
  intro a b
  obtain ⟨τ,rfl⟩ := MulAction.exists_smul_eq (form E).Gal a b
  obtain ⟨k,rfl⟩ := mem_powers_of_prime_card quadratic_order (g':=τ) ne
  induction k with
  | zero => simp
  | succ k ih =>
    change residueRoot P a = residueRoot P (σ^(k+1) • a)
    rw [pow_succ',mul_smul]
    exact ih.trans (fixed (σ^k • a)).symm

/-- The explicit character of the splitting field is unramified at every place away
from 5, including the place above 7. -/
theorem unramified_away_five (P : ClosurePlace) (five : P.valuation (5:Ω)=1) (g : Gal(Ω/E))
    (hg : g ∈ inertiaGroup Gal(Ω/E) P) : character g=1 := by
  apply character_one_of_preserved P five
  intro r
  apply residueRoot_eq_of_close
  rw [Gal.restrict_smul]
  simpa using (mem_inertiaGroup_iff.1 hg).2 r.val
    ((P.valuation_le_one_iff _).2 (integralRoot P r).property)

private def beta : E := (1+QuadField.sqrtNegD 7)/2

private theorem beta_relation : beta^2-beta+2=0 := by
  unfold beta
  have eq := QuadField.sqrtNegD_sq 7
  push_cast at eq
  linear_combination eq/4

/-- Modulo 17 the three residue roots can all be read in the base field. -/
theorem three_base_values (P : ClosurePlace) (above : P.valuation (17:Ω)<1) (r : Roots) :
    ∃ a : E, P.valuation (r.val - algebraMap E Ω a)<1 := by
  let e := algebraMap E Ω
  let u := e beta
  have eq : u^2-u+2=0 := by simpa only [map_add,map_sub,map_pow,map_ofNat,map_zero] using congrArg e beta_relation
  have product : (r.val-e (-3))*(r.val-e (1+beta))*(r.val-e (2-beta))=(17:Ω) := by
    simp only [map_neg,map_ofNat,map_add,map_one,map_sub]
    change (r.val-(-3))*(r.val-(1+u))*(r.val-(2-u))=17
    linear_combination root_equation r - (r.val+3)*eq
  by_contra! all
  have bound := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (all (-3)) (all (1+beta))) (all (2-beta))
  rw [←map_mul,←map_mul,product] at bound
  exact above.not_ge bound

/-- At 17 the character vanishes on the full decomposition group. A base residue
representative is fixed, and a decomposition element preserves the ball around it. -/
theorem trivial_at_seventeen {P : ClosurePlace} {v : FinPlace E} (hP : IsPlaceOver P v)
    (above : v ∈ placesDividing E 17) (g : Gal(Ω/E)) (hg : g ∈ decompGroup Gal(Ω/E) P) :
    character g=1 := by
  have low : P.valuation (17:Ω)<1 := by
    have low₀ := (hP (17 : 𝓞 E)).2 above
    change P.valuation (algebraMap E Ω (algebraMap (𝓞 E) E 17))<1 at low₀
    simpa only [map_ofNat] using low₀
  have five : P.valuation (5:Ω)=1 := hP.valuation_natCast_eq_one_iff.2
    (fun hm ↦ (by decide : ¬(17:ℕ)∣5) ((v.natCast_mem_iff_dvd (p:=17) above).1 hm))
  apply character_one_of_preserved P five
  intro r
  obtain ⟨a,ha⟩ := three_base_values P low r
  have stable : g • P=P := hg
  have close := (smul_apply_smul_lt_one_iff (A:=P) g).2 ha
  rw [stable,smul_sub,AlgEquiv.smul_def,AlgEquiv.smul_def,g.commutes] at close
  apply residueRoot_eq_of_close
  rw [Gal.restrict_smul,show g r.val-r.val=(g r.val-algebraMap E Ω a)-(r.val-algebraMap E Ω a) by ring]
  exact (P.valuation.map_sub _ _).trans_lt (max_lt close ha)

end New.Selmer.CriticalDepth.Seven
