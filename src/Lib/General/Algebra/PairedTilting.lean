module

public import Lib.General.Algebra.FittingIdealsAndLengths
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Noetherian.Orzech

/-!
# Tilting two nested modules

Let `T, F` take values in a product of `r` cyclic modules over a discrete valuation ring.
When `p C ⊆ D ⊆ C` for a uniformizer `p`, both `C` and `D` can be tested off the residual roots
of the same characteristic polynomial of degree at most `r`. A free lift adapted to the smaller
module supplies one endomorphism for both comparisons.
-/

@[expose] public section

noncomputable section
namespace New

open Function Module LinearMap Submodule IsLocalRing

/-- Lift through a surjection while respecting a submodule in the source of the lift.
The allowed target submodule contains all uniformizer multiples. -/
private theorem lift_preserving {O L M Y : Type*} [CommRing O] [DVR O]
    [AddCommGroup L] [Module O L] [Module.Free O L] [Module.Finite O L]
    [AddCommGroup M] [Module O M] [AddCommGroup Y] [Module O Y]
    {p : O} (hp : Irreducible p) (N : Submodule O L) (S : Submodule O M)
    (deep : ∀ x : M, p • x ∈ S) (f : M →ₗ[O] Y) (onto : Surjective f)
    (g : L →ₗ[O] Y) (fits : ∀ x ∈ N, g x ∈ S.map f) :
    ∃ h : L →ₗ[O] M, f ∘ₗ h = g ∧ ∀ x ∈ N, h x ∈ S := by
  classical
  obtain ⟨n, basis⟩ := N.smithNormalForm (Module.Free.chooseBasis O L)
  -- Choose a lift in S for each ambient basis vector that already belongs to N.
  have pick (j) : ∃ v, f v = g (basis.bM j) ∧ (basis.bM j ∈ N → v ∈ S) := by
    by_cases inside : basis.bM j ∈ N
    · obtain ⟨v, hv, eq⟩ := fits _ inside
      exact ⟨v, eq, fun _ ↦ hv⟩
    · obtain ⟨v, eq⟩ := onto (g (basis.bM j))
      exact ⟨v, eq, fun h ↦ (inside h).elim⟩
  choose v hv hs using pick
  let h := basis.bM.constr O v
  have onBasis (j) : h (basis.bM j) = v j := by simp [h]
  refine ⟨h, basis.bM.ext fun j ↦ by simpa [onBasis] using hv j, ?_⟩
  suffices cover : (⊤ : Submodule O N) ≤ S.comap (h ∘ₗ N.subtype) from
    fun x hx ↦ cover (x := ⟨x, hx⟩) trivial
  rw [← basis.bN.span_eq]
  apply span_le.2
  rintro _ ⟨i, rfl⟩
  change h (basis.bN i).val ∈ S
  rw [basis.snf, map_smul, onBasis]
  -- A unit diagonal entry puts the basis vector in N. A nonunit is a uniformizer multiple.
  by_cases unit : IsUnit (basis.a i)
  · have mem : basis.a i • basis.bM (basis.f i) ∈ N := (basis.snf i) ▸ (basis.bN i).property
    exact S.smul_mem _ (hs _ ((N.smul_mem_iff_of_isUnit unit).1 mem))
  · have divides : basis.a i ∈ maximalIdeal O := unit
    rw [hp.maximalIdeal_eq, Ideal.mem_span_singleton] at divides
    obtain ⟨u, eq⟩ := divides
    rw [eq, mul_comm p u, mul_smul]
    exact S.smul_mem u (deep _)

/-- A surjective endomorphism preserves a stable submodule in both directions
when the quotient is Noetherian. -/
private theorem surj_on_stable {O L : Type*} [CommRing O] [AddCommGroup L] [Module O L]
    (N : Submodule O L) [IsNoetherian O (L ⧸ N)] (f : L →ₗ[O] L) (onto : Surjective f)
    (stable : ∀ x ∈ N, f x ∈ N) :
    ∀ y ∈ N, ∃ x ∈ N, f x = y := by
  let q := N.mapQ N f stable
  have surj : Surjective q := by
    intro x
    obtain ⟨y, rfl⟩ := N.mkQ_surjective x
    obtain ⟨z, rfl⟩ := onto y
    exact ⟨N.mkQ z, rfl⟩
  have inj := IsNoetherian.injective_of_surjective_endomorphism q surj
  intro y hy
  obtain ⟨x, rfl⟩ := onto y
  refine ⟨x, ?_, rfl⟩
  apply (Submodule.Quotient.mk_eq_zero N).1
  apply inj
  rw [map_zero]
  exact (Submodule.Quotient.mk_eq_zero N).2 hy

section Span
variable {O B Y : Type*} [CommRing O] [AddCommGroup B] [Module O B]
  [AddCommGroup Y] [Module O Y]
  (T F : B →ₗ[O] Y)

/-- The sum of the slope kernels inside C. Its F-image lies in its T-image. -/
private def slopeSpan (C : Submodule O B) : Submodule O B :=
  ⨆ a : O, C ⊓ (a • T - F).ker

private theorem span_le_ambient (C : Submodule O B) : slopeSpan T F C ≤ C :=
  iSup_le fun _ ↦ inf_le_left

private theorem span_mono {D C : Submodule O B} (le : D ≤ C) : slopeSpan T F D ≤ slopeSpan T F C :=
  iSup_mono fun _ ↦ inf_le_inf_right _ le

private theorem span_image (C : Submodule O B) :
    slopeSpan T F C ≤ ((slopeSpan T F C).map T).comap F := by
  refine iSup_le fun a z ⟨hz, hker⟩ ↦ ?_
  have eq : T (a • z) = F z := by simpa [sub_eq_zero] using hker
  exact ⟨a • z, (slopeSpan T F C).smul_mem a (mem_iSup_of_mem a ⟨hz, hker⟩), eq⟩

private theorem scale_span {D C : Submodule O B} {p : O} (deep : ∀ z ∈ C, p • z ∈ D) :
    ∀ z ∈ slopeSpan T F C, p • z ∈ slopeSpan T F D := by
  suffices le : slopeSpan T F C ≤ (slopeSpan T F D).comap (p • LinearMap.id) from fun x hx ↦ le hx
  refine iSup_le fun a x hx ↦ ?_
  exact mem_iSup_of_mem a ⟨deep x hx.1, (a • T - F).ker.smul_mem p hx.2⟩

private theorem bound_of_image [IsArtinian O Y] [IsNoetherian O Y] (C : Submodule O B) (a : O)
    (covers : (slopeSpan T F C).map T ≤ (slopeSpan T F C).map (a • T - F)) :
    length O ↥(C ⊓ (a • T - F).ker) ≤ length O ↥(C ⊓ T.ker ⊓ (C.map T).comap F) := by
  let A := slopeSpan T F C
  have left : C ⊓ (a • T - F).ker ≤ A ⊓ (a • T - F).ker :=
    le_inf (le_iSup (fun t : O ↦ C ⊓ (t • T - F).ker) a) inf_le_right
  have right : A ⊓ T.ker ≤ C ⊓ T.ker ⊓ (C.map T).comap F :=
    le_inf (inf_le_inf_right _ (span_le_ambient T F C))
      (inf_le_left.trans ((span_image T F C).trans (comap_mono (map_mono (span_le_ambient T F C)))))
  refine (ENat.add_le_add_iff_left (k := length O (A.map (a • T - F))) length_ne_top).1 ?_
  calc
    _ ≤ length O (A.map (a • T - F)) + length O ↥(A ⊓ (a • T - F).ker) :=
      add_le_add_right (length_mono left) _
    _ = length O (A.map T) + length O ↥(A ⊓ T.ker) := by simp only [length_map_add_length_inf_ker]
    _ ≤ _ := add_le_add (length_mono covers) (length_mono right)
end Span

/-- One exceptional list handles two nested modules when the smaller contains every
uniformizer multiple of the larger. There is no free or finite source assumption. -/
theorem tilting_pair {O m B : Type*} [CommRing O] [DVR O] [Fintype m] [AddCommGroup B]
    [Module O B] {I : Ideal O} [IsArtinian O (O ⧸ I)] {p : O} (hp : Irreducible p)
    (T F : B →ₗ[O] m → O ⧸ I) (C D : Submodule O B) (nested : D ≤ C)
    (deep : ∀ x ∈ C, p • x ∈ D) :
    ∃ bad : List (ResidueField O), bad.length ≤ Fintype.card m ∧ ∀ a : O, residue O a ∉ bad →
      (length O ↥(C ⊓ (a • T - F).ker) ≤ length O ↥(C ⊓ T.ker ⊓ (C.map T).comap F)) ∧
      (length O ↥(D ⊓ (a • T - F).ker) ≤ length O ↥(D ⊓ T.ker ⊓ (D.map T).comap F)) := by
  classical
  let A := slopeSpan T F C
  let A₀ := slopeSpan T F D
  let X := A.map T
  have inc : A₀ ≤ A := span_mono T F nested
  have smaller := scale_span T F deep
  let D₀ := A₀.submoduleOf A
  let X₀ := (A₀.map T).submoduleOf X
  -- The free preimage of the larger tame image has rank at most card m.
  let Λ := X.comap (I.mkQ.compLeft m)
  let π : Λ →ₗ[O] X := (I.mkQ.compLeft m).submoduleComap X
  have ontoπ : Surjective π :=
    submoduleComap_surjective_of_surjective _ _ I.mkQ_surjective.comp_left
  let Λ₀ := X₀.comap π
  have projected : D₀.map (T.submoduleMap A) = X₀ := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro ⟨z, hz, eq⟩
      exact ⟨⟨z, inc hz⟩, hz, Subtype.ext eq⟩
  have ontoSmall : Λ₀.map π = X₀ := Submodule.map_comap_eq_of_surjective ontoπ X₀
  have scaleD (x : A) : p • x ∈ D₀ := smaller _ x.property
  have scaleΛ (x : Λ) : p • x ∈ Λ₀ := by
    change π (p • x) ∈ X₀
    rw [map_smul, ← projected]
    obtain ⟨v, eq⟩ := T.submoduleMap_surjective A (π x)
    exact ⟨p • v, scaleD v, by rw [map_smul, eq]⟩
  -- Lift the same two maps used in tilting, respecting the smaller module at both lifts.
  obtain ⟨σ, hσ, σlow⟩ := lift_preserving hp Λ₀ D₀ scaleD (T.submoduleMap A)
    (T.submoduleMap_surjective A) π (fun x hx ↦ projected ▸ hx)
  let G : Λ →ₗ[O] X := F.restrict (span_image T F C) ∘ₗ σ
  have Glow (x : Λ) (hx : x ∈ Λ₀) : G x ∈ Λ₀.map π := by
    rw [ontoSmall]
    exact span_image T F D (σlow x hx)
  obtain ⟨U, hU, Ulow⟩ := lift_preserving hp Λ₀ Λ₀ scaleΛ π ontoπ G Glow
  have tame (x : Λ) : T (σ x) = π x := congrArg Subtype.val (LinearMap.congr_fun hσ x)
  have frob (x : Λ) : (π (U x)).val = F (σ x) := congrArg Subtype.val (LinearMap.congr_fun hU x)
  refine ⟨(U.charpoly.aroots (ResidueField O)).toList, ?_, ?_⟩
  · grw [Multiset.length_toList, Polynomial.card_roots_map_le_natDegree, charpoly_natDegree,
      finrank_le, finrank_pi]
  intro a good
  let V := algebraMap O (Λ →ₗ[O] Λ) a - U
  have bij : Bijective V := by
    have u : IsUnit (U.charpoly.eval a) := by
      simpa [Polynomial.map_monic_ne_zero, charpoly_monic] using good
    rwa [eval_charpoly, ← isUnit_iff_isUnit_det, End.isUnit_iff] at u
  -- Off the characteristic roots, a - U maps both lattices onto themselves.
  have low : ∀ x ∈ Λ₀, V x ∈ Λ₀ :=
    fun x hx ↦ Λ₀.sub_mem (Λ₀.smul_mem a hx) (Ulow x hx)
  have calcValue (x : Λ) : (a • T - F) (σ x) = (π (V x)).val := by
    simp [V, tame, frob]
  constructor
  · apply bound_of_image T F C a
    intro x hx
    obtain ⟨u, hu⟩ := ontoπ.comp bij.surjective ⟨x, hx⟩
    exact ⟨(σ u).val, (σ u).property, (calcValue u).trans (congrArg Subtype.val hu)⟩
  · apply bound_of_image T F D a
    intro x hx
    let xx : X := ⟨x, map_mono inc hx⟩
    obtain ⟨v, hv⟩ := ontoπ xx
    have vlow : v ∈ Λ₀ := by
      change π v ∈ X₀
      rw [hv]
      exact hx
    obtain ⟨u, hul, hu⟩ := surj_on_stable Λ₀ V bij.surjective low v vlow
    refine ⟨(σ u).val, σlow u hul, ?_⟩
    rw [calcValue, hu, hv]

end New

end
