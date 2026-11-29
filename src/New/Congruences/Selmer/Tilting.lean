module

public import Lib.General.Algebra.PairedTilting
public import Mathlib.Algebra.Order.Floor.Div
public import New.Congruences.Selmer.SelmerData
import Lib.GaloisRep.Main.DivisibleSelmerModules
import Mathlib.RingTheory.OrderOfVanishing.Basic

/-!
# Tilting at consecutive Selmer levels

Multiplication by the uniformizer embeds one coefficient level into the next. This preserves
and reflects the Selmer conditions and commutes with both evaluations. Pairing levels gives a
common exception set of size at most `2 * rank * ⌈e / 2⌉` through level `e`.
-/

@[expose] public section

noncomputable section
namespace New.Selmer

open Function Module LinearMap Submodule IsLocalRing NumberField

open Fintype in
/-- Tilting. Let `evγ, evφ` be linear maps to `(O / I) ^ m`, of finite length, and let `C` be a
submodule of their source. For `a` outside at most `card m` residue classes, the kernel of
`a • evγ - evφ` on `C` is no longer than the part of the kernel of `evγ` on `C` that `evφ` maps into
`evγ C`. -/
lemma tilting {O m B : Type*} [CommRing O] [DVR O] [Fintype m] [AddCommGroup B]
    [Module O B] {I : Ideal O} [IsArtinian O (O ⧸ I)] (evγ evφ : B →ₗ[O] m → O ⧸ I)
    (C : Submodule O B) :
    ∃ bad : List (ResidueField O),
      bad.length ≤ card m ∧
      ∀ a : O, residue O a ∉ bad →
        length O ↥(C ⊓ (a • evγ - evφ).ker) ≤ length O ↥(C ⊓ evγ.ker ⊓ (C.map evγ).comap evφ) := by
  obtain ⟨p, hp⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨bad, hcard, both⟩ := tilting_pair hp evγ evφ C C le_rfl (fun z hz ↦ C.smul_mem p hz)
  exact ⟨bad, hcard, fun a ha ↦ (both a ha).1⟩

section Quotient
open Ideal Submodule LinearMap
variable {O : Type} [CommRing O] [DVR O]

/-- Let `b = a c` with `a, c ≠ 0`. Multiplication by `c` identifies `O / a` with the `a`-torsion of
`O / b`. -/
lemma exists_injective_quotSpan_onto_torsion {a b c : O} (ha : a ≠ 0) (hc : c ≠ 0)
    (hb : b = a * c) : ∃ f : QuotSpan a →ₗ[O] QuotSpan b,
      Function.Injective f ∧ ∀ y : QuotSpan b, a • y = 0 → ∃ x : QuotSpan a, f x = y := by
  subst hb
  have h_ker : Ideal.span {a} = ker ((Ideal.span {a * c}).mkQ ∘ₗ (c • 1 : O →ₗ[O] O)) :=
    Ideal.ext (by simp [ker_comp, Ideal.mem_span_singleton, mul_comm c, mul_dvd_mul_iff_right hc])
  refine ⟨(Ideal.span {a}).liftQ _ h_ker.le,
    ker_eq_bot.1 ((Ideal.span {a}).ker_liftQ_eq_bot' _ h_ker), fun y hy ↦ ?_⟩
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
  have h_dvd : a * c ∣ a * s := (Ideal.Quotient.eq_zero_iff_dvd _ _).1 hy
  obtain ⟨t, rfl⟩ : c ∣ s := (mul_dvd_mul_iff_left ha).1 h_dvd
  exact ⟨Ideal.Quotient.mk _ t, rfl⟩

end Quotient

section Image
variable {O B B' Y Y' : Type*} [CommRing O]
  [AddCommGroup B] [Module O B] [AddCommGroup B'] [Module O B']
  [AddCommGroup Y] [Module O Y] [AddCommGroup Y'] [Module O Y']

/-- An injective commuting change of both the source and the reading space preserves the full
tilting comparison, including the preimage of the *realized* tame image on its right side. -/
private theorem transport_bound (j : B →ₗ[O] B') (k : Y →ₗ[O] Y')
    (hj : Injective j) (hk : Injective k)
    (T F : B →ₗ[O] Y) (T' F' : B' →ₗ[O] Y')
    (hT : ∀ z, T' (j z) = k (T z)) (hF : ∀ z, F' (j z) = k (F z)) (C : Submodule O B) (u : O) :
    (length O ↥(C.map j ⊓ (u • T' - F').ker) ≤
      length O ↥(C.map j ⊓ T'.ker ⊓ ((C.map j).map T').comap F')) ↔
    (length O ↥(C ⊓ (u • T - F).ker) ≤ length O ↥(C ⊓ T.ker ⊓ (C.map T).comap F)) := by
  have ker_iff (x : B) : (u • T' - F') (j x) = 0 ↔ (u • T - F) x = 0 := by
    have compare : (u • T' - F') (j x) = k ((u • T - F) x) := by simp [hT, hF]
    rw [compare, show (0:Y') = k 0 from k.map_zero.symm, hk.eq_iff]
  have tame_iff (x : B) : T' (j x) = 0 ↔ T x = 0 := by rw [hT, ← k.map_zero, hk.eq_iff]
  have reads (x : B) : F' (j x) ∈ (C.map j).map T' ↔ F x ∈ C.map T := by
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, eq⟩
      exact ⟨y, hy, hk ((hT _).symm.trans (eq.trans (hF _)))⟩
    · rintro ⟨y, hy, eq⟩
      exact ⟨j y, ⟨y, hy, rfl⟩, (hT y).trans ((congrArg k eq).trans (hF x).symm)⟩
  have folded : (u • T' - F').ker.comap j = (u • T - F).ker := Submodule.ext (ker_iff ·)
  have tame : T'.ker.comap j = T.ker := Submodule.ext (tame_iff ·)
  have fibre : (((C.map j).map T').comap F').comap j = (C.map T).comap F :=
    Submodule.ext (reads ·)
  have same (S : Submodule O B) : length O (S.map j) = length O S :=
    (S.equivMapOfInjective j hj).length_eq.symm
  rw [map_inf_eq_map_inf_comap (f := j) (p' := (u • T' - F').ker),
    map_inf_eq_map_inf_comap (f := j) (p' := T'.ker),
    map_inf_eq_map_inf_comap (f := j) (p' := ((C.map j).map T').comap F'),
    folded, tame, fibre, same, same]
end Image

/-- Both consecutive Selmer levels have the same exceptional list of size at most twice the
lattice rank. The character, ramification set and all linear relations are fixed across levels. -/
theorem tilting_consecutive_selmer {O E n : Type} [CommRing O] [DVR O]
    [Field E] [EmbeddedNumberField E]
    [IsCMField E] [Fintype n] [DecidableEq n] (ρ : Gal(Ω/E) → Matrix n n O)
    (S : Set (FinPlace E)) (K : Set (Gal(Ω/E) →₀ Matrix n n O))
    {p : O} (hp : Irreducible p) {a : O} (ha : a ≠ 0) (τ φ : Gal(Ω/E)) :
    ∃ bad : List (IsLocalRing.ResidueField O), bad.length ≤ 2 * Fintype.card n ∧
      ∀ u : O, IsLocalRing.residue O u ∉ bad →
      ∀ b ∈ ({a, a * p} : Set O),
        let C := selmerModule ρ S K (QuotSpan b)
        let T := evalConjPair (O := O) (n := n) (B := QuotSpan b) τ
        let F := evalConjPair (O := O) (n := n) (B := QuotSpan b) φ
        length O ↥(C ⊓ (u • T - F).ker) ≤ length O ↥(C ⊓ T.ker ⊓ (C.map T).comap F) := by
  classical
  have : IsArtinian O (QuotSpan (a * p)) :=
    (isFiniteLength_iff_isNoetherian_isArtinian.1 (isFiniteLength_quotient_span_singleton O
      (mem_nonZeroDivisors_iff_ne_zero.2 (mul_ne_zero ha hp.ne_zero)))).2
  obtain ⟨f, inj, onto⟩ :=
    exists_injective_quotSpan_onto_torsion ha hp.ne_zero (rfl : a * p = a * p)
  let C := selmerModule ρ S K (QuotSpan (a * p))
  let D := selmerModule ρ S K (QuotSpan a)
  let j := (f.compLeft n).compLeft (Gal(Ω/E))
  let k := f.compLeft (Bool × n)
  have jinj : Injective j := inj.comp_left.comp_left
  have kinj : Injective k := inj.comp_left
  have le : D.map j ≤ C := by
    rintro x ⟨z, hz, rfl⟩
    exact (comp_mem_selmerModule_iff ρ S K inj).2 hz
  -- The high cocycle scaled by p is a-torsion and therefore comes from below.
  have deep (x) (hx : x ∈ C) : p • x ∈ D.map j := by
    let xx : C := ⟨x, hx⟩
    have tors : p • xx ∈ torsionBy O C a := by
      rw [mem_torsionBy_iff, ← mul_smul]
      ext g i
      exact smul_quot_eq_zero_of_dvd dvd_rfl _
    rw [← range_selmerModuleMapOfInjective ρ S K inj onto] at tors
    obtain ⟨z, eq⟩ := tors
    exact ⟨z.val, z.property, congrArg Subtype.val eq⟩
  obtain ⟨bad, count, good⟩ := tilting_pair hp (evalConjPair τ) (evalConjPair φ) C (D.map j) le deep
  refine ⟨bad, by simpa [Fintype.card_prod] using count, ?_⟩
  intro u hu b hb
  obtain eq | eq := Set.mem_insert_iff.1 hb
  · subst b
    -- Transfer the lower comparison back through the coefficient injection.
    exact (transport_bound j k jinj kinj (evalConjPair τ) (evalConjPair φ)
      (evalConjPair τ) (evalConjPair φ) (fun _ ↦ rfl) (fun _ ↦ rfl) D u).1 (good u hu).2
  · obtain rfl := Set.mem_singleton_iff.1 eq
    exact (good u hu).1

open Finset

/-- Pair the indices 1 and 2, then 3 and 4, and so on. An unused last partner has no cost.
The predicate may impose its own level-dependent conditions. -/
private theorem cover_levels {k A : Type*} [DecidableEq k] (res : A → k)
    (ok : ℕ → A → Prop) (d e : ℕ)
    (pair : ∀ j : ℕ, ∃ bad : Finset k, #bad ≤ d ∧ ∀ u, res u ∉ bad →
      ok (2 * j + 1) u ∧ ok (2 * j + 2) u) :
    ∃ bad : Finset k, #bad ≤ d * ((e + 1)/2) ∧
      ∀ m ∈ Icc 1 e, ∀ u, res u ∉ bad → ok m u := by
  classical
  choose! bad count good using pair
  let blocks := Finset.range ((e + 1)/2)
  refine ⟨blocks.biUnion bad, ?_, ?_⟩
  · simpa [blocks, mul_comm] using card_biUnion_le_card_mul blocks bad d (fun j _ ↦ count j)
  intro m hm u outside
  obtain ⟨pos, top⟩ := mem_Icc.1 hm
  let j := (m - 1)/2
  have inside : j ∈ blocks := Finset.mem_range.2 (by dsimp [j]; omega)
  have pairOk := good j u (fun hu ↦ outside (mem_biUnion.2 ⟨j, inside, hu⟩))
  obtain eq | eq : m = 2 * j + 1 ∨ m = 2 * j + 2 := by dsimp [j]; omega
  · exact eq ▸ pairOk.1
  · exact eq ▸ pairOk.2

/-- All levels 1 through e of the same Selmer presentation share this many exceptional
residue classes. At an odd endpoint the second level of the last pair is simply unused. -/
theorem tilting_selmer_powers {O E n : Type} [CommRing O] [DVR O] [Field E] [EmbeddedNumberField E]
    [IsCMField E] [Fintype n] [DecidableEq n] (ρ : Gal(Ω/E) → Matrix n n O)
    (S : Set (FinPlace E)) (K : Set (Gal(Ω/E) →₀ Matrix n n O))
    {p : O} (hp : Irreducible p) (τ φ : Gal(Ω/E)) (e : ℕ) :
    ∃ bad : Finset (ResidueField O), #bad ≤ 2 * Fintype.card n * (e ⌈/⌉ 2) ∧
      ∀ m ∈ Icc 1 e, ∀ u : O, residue O u ∉ bad →
        let C := selmerModule ρ S K (QuotSpan (p ^ m))
        let T := evalConjPair (O := O) (n := n) (B := QuotSpan (p ^ m)) τ
        let F := evalConjPair (O := O) (n := n) (B := QuotSpan (p ^ m)) φ
        length O ↥(C ⊓ (u • T - F).ker) ≤ length O ↥(C ⊓ T.ker ⊓ (C.map T).comap F) := by
  classical
  have pairs : e ⌈/⌉ 2 = (e + 1)/2 := by
    rw [Nat.ceilDiv_eq_add_pred_div]
    congr 1
  rw [pairs]
  apply cover_levels (residue O)
  intro j
  obtain ⟨bad, count, good⟩ :=
    tilting_consecutive_selmer ρ S K hp (pow_ne_zero (2 * j + 1) hp.ne_zero) τ φ
  refine ⟨bad.toFinset, bad.toFinset_card_le.trans count, ?_⟩
  intro u hu
  have selected := good u (fun h ↦ hu (List.mem_toFinset.2 h))
  refine ⟨selected _ (Set.mem_insert _ _), ?_⟩
  exact selected (p ^ (2 * j + 2)) (Set.mem_insert_of_mem _
    (Set.mem_singleton_iff.2 (pow_succ p (2 * j + 1))))

end New.Selmer

end
