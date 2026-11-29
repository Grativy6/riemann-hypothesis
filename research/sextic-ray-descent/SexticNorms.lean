import SexticField
import IdealOrbit
import NormTransfers

noncomputable section

namespace New.Selmer.ClassTransfer.Sextic

open NumberField Polynomial Module Function
open New.Selmer.CriticalDepth.Seven
open scoped NumberField nonZeroDivisors Pointwise Classical

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
attribute [local instance] Fintype.ofFinite

/-- The field on which the actual cubic character becomes trivial is precisely the
root field used for the three ideal norms. -/
theorem kernel_fixing : character.ker=F.fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker,kernel_iff_fixes_roots,IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro fixed
    have all : g.toAlgHom.comp F.val=F.val :=
      IntermediateField.adjoin_algHom_ext E (fun x hx ↦ fixed ⟨x,hx⟩)
    intro x hx
    exact DFunLike.congr_fun all ⟨x,hx⟩
  · intro fixed r
    exact fixed r.1 (IntermediateField.subset_adjoin _ _ r.2)

theorem fixed_kernel : IntermediateField.fixedField character.ker=F := by
  rw [kernel_fixing,InfiniteGalois.fixedField_fixingSubgroup]

def cubicEmbedding (x : Root) : K →ₐ[ℚ] F :=
  powerBasis.lift x.val (by rw [minimum];exact (Polynomial.mem_rootSet.mp x.property).2)

theorem cubicEmbedding_root (x : Root) : cubicEmbedding x root=x.val := by
  change cubicEmbedding x powerBasis.gen=x.val
  apply powerBasis.lift_gen

/-- An automorphism of the sextic field fixing one of its three roots lies over a
copy of the class-one cubic field. The quadratic norm gives an inverse pair. -/
theorem pair_norm {σ : G} (nonidentity : σ≠1) (x : Root) (fixed : σ x.val=x.val)
    (I : (Ideal (𝓞 F))⁰) :
    ClassGroup.mk0 I * ClassGroup.mk0 (conjugateIdeal σ I)=1 := by
  let e := cubicEmbedding x
  have fixes : σ.toAlgHom.comp e=e := by
    apply AdjoinRoot.algHom_ext
    change σ (cubicEmbedding x root)=cubicEmbedding x root
    rw [cubicEmbedding_root,fixed]
  let : Algebra K F := e.toRingHom.toAlgebra
  let : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' e.comp_algebraMap.symm
  let : IsGalois K F := IsGalois.tower_top_of_isGalois ℚ K F
  let lift : Gal(F/K) := { σ with commutes' := fun z ↦ DFunLike.congr_fun fixes z }
  have ne : lift≠1 := by
    intro h
    exact nonidentity (AlgEquiv.ext fun z ↦ DFunLike.congr_fun h z)
  have card : Nat.card Gal(F/K)=2 := by
    rw [IsGalois.card_aut_eq_finrank]
    have tower := finrank_mul_finrank ℚ K F
    rw [degree_three,degree_over_rational] at tower
    omega
  let : IsPrincipalIdealRing (𝓞 K) := NumberField.classNumber_eq_one_iff.1 class_number_cubic
  have norm := conjugate_class_product (R:=𝓞 K) (U:=Gal(F/K)) I
  rw [product_two card lift ne,conjugateIdeal_one] at norm
  exact norm

private theorem reflections :
    ∀ p : Equiv.Perm (Fin 3), p^3=1 → p≠1 →
    ∃ s t : Equiv.Perm (Fin 3), s≠1 ∧ t≠1 ∧ (∃ i, s i=i) ∧ (∃ i, t i=i) ∧ s*t=p := by decide

/-- Every ideal class of the named sextic field is killed by three. Two
transpositions invert the ideal class and their product is a rotation fixing it.
The remaining norm is to the class-one quadratic field. -/
theorem class_cube (a : ClassGroup (𝓞 F)) : a^3=1 := by
  obtain ⟨I,rfl⟩ := ClassGroup.mk0_surjective a
  let c (g : G) := ClassGroup.mk0 (conjugateIdeal g I)
  have card : Nat.card H=3 := (IsGalois.card_aut_eq_finrank E F).trans degree_over_quadratic
  have : Nontrivial H := Finite.one_lt_card_iff_nontrivial.1 (by rw [card];decide)
  obtain ⟨r,ne⟩ := exists_ne (1:H)
  have ord : orderOf r=3 := ((Nat.dvd_prime (by decide : Nat.Prime 3)).1
    (card ▸ orderOf_dvd_natCard r)).resolve_left (fun h ↦ ne (orderOf_eq_one_iff.1 h))
  have cube : r^3=1 := ord ▸ pow_orderOf_eq_one r
  have sq : r^2≠1 := by
    intro h
    have wrong := orderOf_dvd_of_pow_eq_one h
    rw [ord] at wrong
    exact (by decide : ¬3∣2) wrong
  let inc : H →* G := AlgEquiv.restrictScalarsHom ℚ
  let perm := permEquiv.toMonoidHom.comp inc
  have neq : perm r≠1 := by
    intro eq
    exact ne ((permEquiv.injective.comp (AlgEquiv.restrictScalars_injective ℚ))
      (eq.trans (map_one perm).symm))
  obtain ⟨s,t,hs,ht,⟨i,hi⟩,⟨j,hj⟩,prod⟩ := reflections (perm r)
    (by rw [←map_pow,cube,map_one]) neq
  let S := permEquiv.symm s
  let T := permEquiv.symm t
  have flip (u : Equiv.Perm (Fin 3)) (nu : u≠1) (i : Fin 3) (fix : u i=i) (g : G) :
      c (permEquiv.symm u*g)=(c g)⁻¹ := by
    have nu' : permEquiv.symm u≠1 := fun h ↦ nu (permEquiv.symm.injective (h.trans (map_one _).symm))
    have fixed : permHom (permEquiv.symm u) i=i := by change permEquiv (permEquiv.symm u) i=i;simpa using fix
    have pair := pair_norm nu' (numberRoots.symm i) (fixed_root fixed) (conjugateIdeal g I)
    change ClassGroup.mk0 (conjugateIdeal (permEquiv.symm u*g) I)=_
    rw [conjugateIdeal_mul]
    exact eq_inv_of_mul_eq_one_left (by rwa [mul_comm])
  have st : S*T=inc r := by
    apply permEquiv.injective
    simpa [S,T,perm] using prod
  let : IsPrincipalIdealRing (𝓞 E) := NumberField.classNumber_eq_one_iff.1 base_class_number
  have norm := conjugate_class_product (R:=𝓞 E) (U:=H) I
  rw [product_three card r ne sq] at norm
  have norm' : c 1*c (S*T)*c ((S*T)^2)=1 := by
    rw [st,←map_pow]
    exact norm
  have out := cube_of_class_table S T c (flip s hs i hi) (flip t ht j hj) norm'
  simpa [c] using out

end New.Selmer.ClassTransfer.Sextic
