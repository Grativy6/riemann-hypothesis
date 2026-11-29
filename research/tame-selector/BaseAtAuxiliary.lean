import SlopeChange
import Lib.ClassField.Global.Chebotarev

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open NumberField Polynomial IsLocalRing Multiplicative New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField Pointwise

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra
private local instance : Fact (((form E).map (algebraMap E Ω)).Splits) := ⟨IsAlgClosed.splits _⟩

theorem coefficients (s : Site) :
    s.roots 0+s.roots 1+s.roots 2=0 ∧
    s.roots 0*s.roots 1+s.roots 0*s.roots 2+s.roots 1*s.roots 2= -5 ∧
    s.roots 0*s.roots 1*s.roots 2=5 := by cases s <;> decide

/-- In the residue field of any closure place over q, each cubic root agrees
with one of the three explicit rational integers. -/
theorem rational_residue (s : Site) (P : ClosurePlace) (low : P.valuation (s.q:Ω)<1) (r : Roots) :
    ∃ i : Fin 3, P.valuation (r.val-((s.roots i).val:Ω))<1 := by
  have inMax : IsLocalRing.residue P (s.q:P)=0 :=
    (IsLocalRing.residue_eq_zero_iff _).2 ((P.valuation_lt_one_iff (s.q:P)).2 (by simpa using low))
  have qzero : (s.q : ResidueField P)=0 := by simpa only [map_natCast] using inMax
  let : CharP (ResidueField P) s.q := (CharP.charP_iff_prime_eq_zero (Fact.out : s.q.Prime)).2 qzero
  let e := ZMod.castHom (dvd_refl s.q) (ResidueField P)
  let x := IsLocalRing.residue P (New.Selmer.CriticalDepth.Seven.integralRoot P r)
  have rootPoly : x^3-5*x-5=0 := by
    have eq : (New.Selmer.CriticalDepth.Seven.integralRoot P r)^3-5*New.Selmer.CriticalDepth.Seven.integralRoot P r-5=0 := Subtype.ext (New.Selmer.CriticalDepth.Seven.root_equation r)
    simpa only [map_sub,map_pow,map_mul,map_ofNat,map_zero] using congrArg (IsLocalRing.residue P) eq
  obtain ⟨hs,hp,hn⟩ := coefficients s
  have sum : e (s.roots 0)+e (s.roots 1)+e (s.roots 2)=0 := by simpa only [map_add,map_zero] using congrArg e hs
  have pair : e (s.roots 0)*e (s.roots 1)+e (s.roots 0)*e (s.roots 2)+e (s.roots 1)*e (s.roots 2)= -5 := by
    simpa only [map_add,map_mul,map_neg,map_ofNat] using congrArg e hp
  have prod : e (s.roots 0)*e (s.roots 1)*e (s.roots 2)=5 := by
    simpa only [map_mul,map_ofNat] using congrArg e hn
  have factors : (x-e (s.roots 0))*(x-e (s.roots 1))*(x-e (s.roots 2))=0 := by
    linear_combination rootPoly-x^2*sum+x*pair-prod
  obtain ⟨i,eq⟩ : ∃ i : Fin 3, x=e (s.roots i) := by
    rcases mul_eq_zero.1 factors with h|h
    · rcases mul_eq_zero.1 h with h|h
      · exact ⟨0,sub_eq_zero.1 h⟩
      · exact ⟨1,sub_eq_zero.1 h⟩
    · exact ⟨2,sub_eq_zero.1 h⟩
  refine ⟨i,?_⟩
  have lift : e (s.roots i)=((s.roots i).val : ResidueField P) := by
    rw [←map_natCast e,ZMod.natCast_zmod_val]
  have zero : IsLocalRing.residue P (New.Selmer.CriticalDepth.Seven.integralRoot P r-((s.roots i).val:P))=0 := by
    rw [map_sub,map_natCast,sub_eq_zero]
    exact eq.trans lift
  have small := (P.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 zero)
  have sub : algebraMap P Ω (New.Selmer.CriticalDepth.Seven.integralRoot P r-((s.roots i).val:P)) =
      r.val-((s.roots i).val:Ω) := by rw [map_sub,map_natCast];rfl
  rw [←sub]
  exact small

/-- The whole decomposition group over E fixes the sextic at either rational
auxiliary prime, for every choice of closure place above it. -/
theorem base_group_fixes (s : Site) {P : ClosurePlace} {v : FinPlace E}
    (hv : IsPlaceOver P v) (above : v ∈ placesDividing E s.q)
    (g : Gal(Ω/E)) (hg : g ∈ decompGroup Gal(Ω/E) P) : character g=1 := by
  have low : P.valuation (s.q:Ω)<1 := hv.valuation_natCast_lt_one_iff.2 above
  have five : P.valuation (5:Ω)=1 := hv.valuation_natCast_eq_one_iff.2
    (fun hm ↦ (show ¬s.q∣5 by cases s <;> decide) ((v.natCast_mem_iff_dvd (p:=s.q) above).1 hm))
  apply character_one_of_preserved P five
  intro r
  obtain ⟨i,small⟩ := rational_residue s P low r
  let n := (s.roots i).val
  have stable : g • P=P := hg
  have close := (smul_apply_smul_lt_one_iff (A:=P) g).2 small
  rw [stable,smul_sub,AlgEquiv.smul_def,AlgEquiv.smul_def,map_natCast] at close
  apply residueRoot_eq_of_close
  rw [Gal.restrict_smul,show g r.val-r.val=(g r.val-(n:Ω))-(r.val-(n:Ω)) by ring]
  exact (P.valuation.map_sub _ _).trans_lt (max_lt close small)

abbrev sitePlace (p : Position) : FinPlace E := (namedPlace p).below E

theorem base_norm (p : Position) : (sitePlace p).q=p.1.q := by
  have q := named_residue_size p.1 p.2.1 p.2.2
  have prime : (namedPlace p).q.Prime := q ▸ (Fact.out : p.1.q.Prime)
  exact (FinPlace.q_eq_q_below_of_prime (K:=E) prime).symm.trans q

theorem base_above (p : Position) : sitePlace p ∈ placesDividing E p.1.q := by
  let w := namedPlace p
  have localPlace := w.isPlaceOver_placeOver
  exact (localPlace.isPlaceOver_below (K:=E)).valuation_natCast_lt_one_iff.1
    (localPlace.valuation_natCast_lt_one_iff.2 (named_divides p))

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
