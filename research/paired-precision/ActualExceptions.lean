import FullReadout
import ImageBalance
import New.Congruences.Selmer.Descent

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function NumberField Multiplicative Module LinearMap Submodule IsLocalRing Matrix.Module
open New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven Principal
open New.Selmer.ClassTransfer.Sextic.Ray.Action Both
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
  (rho : T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character))
  (marker : character T.γ=xi) {v5 : FinPlace E} (five : v5 ∈ placesDividing E 5)
  (shape : S=insert v5 (placesDividing E 17).toFinite.toFinset) (strict : ∀ w, T.Z w=⊥)

/-- Actual strict failure of the comparison in the maintained `tilting` theorem. -/
def exceptional (s : Site) (f : Gal(Ω/E)) (u : O.val) : Prop :=
  let C := ModuleAt T
  let t := evalConjPair (E:=E) (O:=O.val) (n:=Unit) (B:=Level O) (lies (slot s)).tameGenerator
  let v := evalConjPair (E:=E) (O:=O.val) (n:=Unit) (B:=Level O) f
  length O.val ↥(C ⊓ t.ker ⊓ (C.map t).comap v)<length O.val ↥(C ⊓ (u • t-v).ker)

include rho marker five shape strict in
theorem tame_kernel (s : Site) :
    ModuleAt T ⊓ (evalConjPair (E:=E) (O:=O.val) (n:=Unit) (B:=Level O) (lies (slot s)).tameGenerator).ker=⊥ := by
  apply eq_bot_iff.2
  rintro c ⟨hc,zero⟩
  have small : (⟨c,hc⟩ : ModuleAt T)=0 :=
    (tame_bijective T e rho marker five shape strict s).1
      ((LinearMap.mem_ker.1 zero).trans (map_zero (tameRead T s)).symm)
  exact (Submodule.mem_bot O.val).2 (congrArg Subtype.val small)

include rho marker five shape strict in
private theorem exceptional_of_witness (s : Site) (f : Gal(Ω/E)) (u : O.val)
    {z : Gal(Ω/E) → Level O} (mem : (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T)
    (nonzero : z≠0)
    (values : ∀ b, reduce O u*z (idOrConjInv b (lies (slot s)).tameGenerator)=z (idOrConjInv b f)) :
    exceptional T s f u := by
  let c (g : Gal(Ω/E)) (_ : Unit) := z g
  let t := evalConjPair (E:=E) (O:=O.val) (n:=Unit) (B:=Level O) (lies (slot s)).tameGenerator
  let v := evalConjPair (E:=E) (O:=O.val) (n:=Unit) (B:=Level O) f
  have pass : c ∈ (u • t-v).ker := by
    ext ⟨b,⟨⟩⟩
    exact sub_eq_zero.2 (values b)
  have classNonzero : c≠0 := fun eq ↦ nonzero (funext fun g ↦ congrFun₂ eq g ())
  have : Nontrivial ↥(ModuleAt T ⊓ (u • t-v).ker) :=
    ⟨⟨⟨c,mem,pass⟩,0,fun h ↦ classNonzero (congrArg Subtype.val h)⟩⟩
  change length O.val ↥(ModuleAt T ⊓ t.ker ⊓ ((ModuleAt T).map t).comap v) <
    length O.val ↥(ModuleAt T ⊓ (u • t-v).ker)
  have bl : ModuleAt T ⊓ t.ker=⊥ := tame_kernel T e rho marker five shape strict s
  rw [bl,bot_inf_eq,length_bot]
  exact length_pos

private theorem lift_unit (O : CoeffRing 17) {x : O.val} (u : IsUnit (reduce O x)) : IsUnit x := by
  let : Nontrivial (Level O) := ⟨⟨17,0,seventeen_survives O⟩⟩
  have : IsLocalHom (reduce O) := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  exact isUnit_of_map_unit (reduce O) x u

include rho marker five shape strict in
/-- For every actual arithmetic Frobenius at the first marked place, two distinct unit residue
classes have lifts at which the full untied module violates the comparison. Every other residue
works at every lift. This is the sharp rank-one case of the two-coordinate bound. -/
theorem sharp_first (f : Gal(Ω/E)) (hf : IsFrob P₀ v₀.q f) :
    ∃ u v : O.valˣ, residue O (u:O.val) ≠ residue O (v:O.val) ∧
      exceptional T .first f u ∧ exceptional T .first f v ∧
      ∀ a : O.val, residue O a≠residue O (u:O.val) → residue O a≠residue O (v:O.val) →
        ¬exceptional T .first f a := by
  let k := modMap O
  let r := (reduce O).comp e
  let ξ := aligned r T.γ
  let d := k (tameDigit (slot .first))
  let n := k (shift .first hf)
  have cubic := (aligned_weight r T.γ marker).1
  have du : IsUnit d := (tame_digit_unit _).map k
  let : Nontrivial (Level O) := ⟨⟨17,0,seventeen_survives O⟩⟩
  have modulus : (289:Level O)=0 := level_kills O
  have make (L : Level O) (root : L^2-135*L+105=0) (off : IsUnit (L-n)) :
      ∃ u : O.valˣ, reduce O (u:O.val)*d=n-L ∧ exceptional T .first f u := by
    obtain ⟨inv,hi⟩ := isUnit_iff_exists_inv.1 du
    let m := (n-L)*inv
    have invUnit : IsUnit inv := isUnit_iff_exists_inv.2 ⟨d,mul_comm inv d ▸ hi⟩
    have negunit : IsUnit (n-L) := by simpa [neg_sub] using off.neg
    obtain ⟨o,ho⟩ : ∃ o : O.val, reduce O o=m := Ideal.Quotient.mk_surjective m
    have own : IsUnit o := lift_unit O (ho ▸ negunit.mul invUnit)
    obtain ⟨u,ou⟩ := own
    have hU : reduce O (u:O.val)*d=n-L := by
      rw [ou,ho]
      change (n-L)*inv*d=n-L
      rw [mul_assoc,mul_comm inv,hi,mul_one]
    have inverse : d=reduce O (↑u⁻¹:O.val)*(n-L) := by
      rw [←hU,←mul_assoc,←map_mul,Units.inv_mul,map_one,one_mul]
    obtain ⟨z,rep,_⟩ := realizes_unique k r T.γ marker 57 (L-185)
    have mem := mem_named_module T e rho marker (places_over_five T v5 five shape) rep
    obtain ⟨pars,μ,hz,hw,matchedLocal,law⟩ := rep
    let row0 := pairValue .first 0 (Z pars .first) (W ξ pars .first)
    let row1 := pairValue .first 1 (Z pars .first) (W ξ pars .first)
    have col0 : row0=L*Z pars .first := by
      change 185*Z pars .first+57*W ξ pars .first=_
      rw [hz,hw];ring
    have col1 : row1=L*W ξ pars .first := by
      change 206*Z pars .first+239*W ξ pars .first=_
      rw [hz,hw]
      linear_combination -root+(L-112)*modulus
    have doTie := sum_equations k ξ cubic pars μ matchedLocal z law.2.2 .first hf
    have passing := (doTie (reduce O (↑u⁻¹:O.val))).2 (by
      change d*Z pars .first=reduce O (↑u⁻¹:O.val)*(n*Z pars .first-row0) ∧
        d*W ξ pars .first=reduce O (↑u⁻¹:O.val)*(n*W ξ pars .first-row1)
      rw [col0,col1,inverse];constructor <;> ring)
    have zNonzero : z≠0 := by
      intro eq
      have zeros (b : Bool) : z (idOrConjInv b (lies (slot .first)).tameGenerator)=
          (0:Level O)*z (idOrConjInv b f) := by simp [eq]
      have dead := ((doTie 0).1 zeros).1
      change d*Z pars .first=0*_ at dead
      rw [hz,zero_mul] at dead
      have unit57 : IsUnit (57:Level O) := IsUnit.of_mul_eq_one _ (show (57:Level O)*71=1 by
        linear_combination 14*modulus)
      exact (du.mul unit57).ne_zero dead
    refine ⟨u,hU,exceptional_of_witness T e rho marker five shape strict .first f u mem zNonzero ?_⟩
    intro b
    rw [passing b,←mul_assoc,←map_mul,Units.mul_inv,map_one,one_mul]
  obtain ⟨_,_,tr,det⟩ := trace_det k ξ cubic
  have roots := offset_units k ξ cubic (shift .first hf)
  obtain ⟨u,hu,badu⟩ := make (value ξ) (by linear_combination value ξ*tr-det) roots.1
  obtain ⟨v,hv,badv⟩ := make (value (ξ^2)) (by linear_combination value (ξ^2)*tr-det) roots.2
  have product : (reduce O (u:O.val)-reduce O (v:O.val))*d=value (ξ^2)-value ξ := by linear_combination hu-hv
  have gap : IsUnit ((u:O.val)-(v:O.val)) := by
    apply lift_unit O
    rw [map_sub]
    exact (IsUnit.mul_iff.1 (product ▸ eigen_gap_unit k ξ cubic)).1
  have ne : residue O (u:O.val)≠residue O (v:O.val) := by
    apply sub_ne_zero.1
    have nz := (gap.map (residue O)).ne_zero
    simpa only [map_sub] using nz
  have : NeZero ((17:O.val)^2) := ⟨by norm_num⟩
  obtain ⟨bad,card,good⟩ := tilting (evalConjPair (E:=E) (O:=O.val) (n:=Unit) (B:=Level O) (lies (slot .first)).tameGenerator)
    (evalConjPair f) (ModuleAt T)
  have allowed (a : O.val) (h : residue O a∉bad) : ¬exceptional T .first f a := not_lt_of_ge (good a h)
  have memberU : residue O (u:O.val)∈bad := by by_contra absent;exact allowed u absent badu
  have memberV : residue O (v:O.val)∈bad := by by_contra absent;exact allowed v absent badv
  have size : bad.toFinset.card ≤ 2 := bad.toFinset_card_le.trans (by simpa [Fintype.card_prod] using card)
  have pair : ({residue O (u:O.val),residue O (v:O.val)} : Finset (ResidueField O)) ⊆ bad.toFinset := by
    intro x hx
    simpa using (show x∈bad from (Finset.mem_insert.1 hx).elim (fun a ↦ a ▸ memberU)
      (fun a ↦ (Finset.mem_singleton.1 a) ▸ memberV))
  have eq := Finset.eq_of_subset_of_card_le pair (by simpa [ne] using size)
  refine ⟨u,v,ne,badu,badv,?_⟩
  intro a au av
  apply allowed
  intro inside
  have h := List.mem_toFinset.2 inside
  rw [←eq] at h
  simp [au,av] at h

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
