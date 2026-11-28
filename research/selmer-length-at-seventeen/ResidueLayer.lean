import PowerPlateau
import FiniteInertia

noncomputable section

namespace New.Selmer.LengthAudit

open Module Submodule IsDiscreteValuationRing IsLocalRing Matrix.Module
open scoped Classical

variable {A E : Type} [CommRing A] [DVR A] [Field E] [EmbeddedNumberField E]

/-- Projection from the next finite coefficient layer to the residue field. -/
def firstReading {π : A} (hπ : Irreducible π) (d : ℕ) :
    QuotSpan (π^(d+1)) →ₗ[A] (A ⧸ IsLocalRing.maximalIdeal A) :=
  (Ideal.span {π^(d+1)}).liftQ (IsLocalRing.maximalIdeal A).mkQ (by
    rw [Submodule.ker_mkQ,hπ.maximalIdeal_eq,Ideal.span_singleton_le_span_singleton]
    simp [pow_succ])

theorem kill_iff_first_zero {π : A} (hπ : Irreducible π) (d : ℕ) (x : QuotSpan (π^(d+1))) :
    π^d • x = 0 ↔ firstReading hπ d x = 0 := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Ideal.Quotient.mk (Ideal.span {π^(d+1)}) (π^d*a) = 0 ↔ residue A a = 0
  rw [Ideal.Quotient.eq_zero_iff_dvd, residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton,
    pow_succ, mul_dvd_mul_iff_left (pow_ne_zero d hπ.ne_zero)]

omit [DVR A] in
/-- Even when a coefficient map has kernel, applying it to a cocycle preserves every
homogeneous Selmer condition and local constancy. -/
theorem map_coefficients {n B C : Type} [Fintype n] [DecidableEq n] [AddCommGroup B] [Module A B]
    [AddCommGroup C] [Module A C] {ρ : Gal(Ω/E) → Matrix n n A} {S : Set (FinPlace E)}
    {L : Set (Gal(Ω/E) →₀ Matrix n n A)} (f : B →ₗ[A] C) {z : Gal(Ω/E) → n → B}
    (hz : z ∈ selmerModule ρ S L B) : (fun g i ↦ f (z g i)) ∈ selmerModule ρ S L C := by
  refine ⟨(comp_mem_obeying_iff f).2 ?_, hz.2.comp (fun v : n → B ↦ f ∘ v)⟩
  intro row hr i
  rw [(mem_obeying.1 hz.1) row hr,Pi.zero_apply,map_zero]

def scalarLine {G R : Type} [Group G] [CommRing R] (χ : G →* R) : G →* Matrix Unit Unit R :=
  (algebraMap R (Matrix Unit Unit R)).toMonoidHom.comp χ

theorem scalarLine_apply {G R B : Type} [Group G] [CommRing R] [AddCommGroup B] [Module R B]
    (χ : G →* R) (g : G) (u : Unit → B) : scalarLine χ g • u = χ g • u := by
  change (algebraMap R (Matrix Unit Unit R) (χ g)) • u = _
  rw [Algebra.algebraMap_eq_smul_one,smul_assoc,one_smul]

/-- At the first precision above πᵈ the representation may still be trivial on inertia.
A Frobenius difference of exact order d then kills every inertia reading in the residue field. -/
theorem first_inertia_zero {π : A} (hπ : Irreducible π) (d m : ℕ) (χ : Gal(Ω/E) →* A)
    (kill : π^(d+1) ∣ (m : A)) {v : FinPlace E} {P : ClosurePlace} (hP : IsPlaceOver P v)
    (away : P.valuation m = 1)
    (inert : ∀ g ∈ inertiaGroup Gal(Ω/E) P, π^(d+1) ∣ χ g - 1)
    {φ : Gal(Ω/E)} (hf : IsFrob P v.q φ) (diff : ∃ u : Aˣ, χ φ - v.q = u*π^d)
    {c : Gal(Ω/E) → Unit → QuotSpan (π^(d+1))}
    (coc : ∀ g h, c (g*h) = c g + scalarLine χ g • c h) (lc : IsLocallyConstant c)
    (s : inertiaGroup Gal(Ω/E) P) (i : Unit) : firstReading hπ d (c s i) = 0 := by
  let e := Ideal.Quotient.mk (Ideal.span {π^(d+1)})
  let ψ := e.toMonoidHom.comp χ
  have co (g h) : c (g*h) = c g + scalarLine ψ g • c h := by
    rw [coc,scalarLine_apply,scalarLine_apply]
    rfl
  have hu (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) P) : scalarLine ψ g = 1 := by
    have eq : ψ g = 1 := by
      apply sub_eq_zero.1
      change e (χ g) - 1 = 0
      rw [← map_one e, ← map_sub]
      exact (Ideal.Quotient.eq_zero_iff_dvd _ _).2 (inert g hg)
    change algebraMap _ _ (ψ g) = _
    rw [eq,map_one]
  have killed (b : QuotSpan (π^(d+1))) : m • b = 0 := by
    simpa [Nat.cast_smul_eq_nsmul] using smul_quot_eq_zero_of_dvd kill b
  have he := congrFun (frobenius_inertia co hP hu away killed lc hf s) i
  rw [scalarLine_apply] at he
  have hz : (χ φ - (v.q : A)) • c s i = 0 := by
    rw [sub_smul,sub_eq_zero,Nat.cast_smul_eq_nsmul]
    exact he
  obtain ⟨u,eq⟩ := diff
  rw [eq,mul_smul,u.isUnit.smul_eq_zero] at hz
  exact (kill_iff_first_zero hπ d _).1 hz

/-- Removing the places U kills the untwisted residual module. If their inertia is trivial at
precision d+1 and their Frobenius differs from the residue norm at exact depth d, the full
divisible Selmer module on S ∪ U has precisely its finite length at depth d. Reduction of χ
is implicit in its action on the residue field, allowing a p-power twist with the same reduction. -/
theorem length_eq_at_frobenius_depth {π : A} (hπ : Irreducible π) (d m : ℕ) (χ : Gal(Ω/E) →* A)
    (S U : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix Unit Unit A))
    (closed : selmerModule (scalarLine χ) S L (ResidueField A) = ⊥) (kill : π^(d+1) ∣ (m : A))
    (gap : ∀ v ∈ U, v ∉ placesDividing E m ∧ ∀ P : ClosurePlace, IsPlaceOver P v →
      (∀ g ∈ inertiaGroup Gal(Ω/E) P, π^(d+1) ∣ χ g - 1) ∧
      ∃ φ : Gal(Ω/E), IsFrob P v.q φ ∧ ∃ u : Aˣ, χ φ - v.q = u*π^d) :
    length A (selmerModule (scalarLine χ) (S ∪ U) L (DivisibleQuot A)) =
      length A (selmerModule (scalarLine χ) (S ∪ U) L (QuotSpan (π^d))) := by
  apply length_eq_of_next_quotient _ _ _ hπ
  intro c hc
  let f : QuotSpan (π^(d+1)) →ₗ[A] ResidueField A := firstReading hπ d
  have mapped := mem_selmerModule_iff.1 (map_coefficients f hc)
  have small : (fun g i ↦ f (c g i)) ∈ selmerModule (scalarLine χ) S L (ResidueField A) := by
    refine mem_selmerModule_iff.2 ⟨mapped.1,?_,mapped.2.2.1,mapped.2.2.2⟩
    rintro g ⟨v,hv,P,hP,hg⟩
    by_cases hu : v ∈ U
    · obtain ⟨away,loc⟩ := gap v hu
      obtain ⟨inert,φ,hφ,diff⟩ := loc P hP
      exact funext fun i ↦ first_inertia_zero hπ d m χ kill hP (hP.valuation_natCast_eq_one_iff.2 away)
        inert hφ diff (mem_selmerModule_iff.1 hc).1 (mem_selmerModule_iff.1 hc).2.2.2 ⟨g,hg⟩ i
    · exact mapped.2.1 g ⟨v,fun h ↦ h.elim hv hu,P,hP,hg⟩
  rw [closed,Submodule.mem_bot] at small
  exact funext₂ fun g i ↦ (kill_iff_first_zero hπ d _).2 (congrFun₂ small g i)

end New.Selmer.LengthAudit
