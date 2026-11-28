import FrobeniusRead
import ChangeOfField

noncomputable section

namespace New.Selmer.DatumAudit

open Filter Finset Matrix.Module
open scoped Classical

variable {E K : Type} [Field E] [EmbeddedNumberField E] [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
  (θ : Gal(Ω/E) →* K)

def separated (U : Set (FinPlace E)) : Prop :=
  ∀ v ∈ U, v ∉ placesDividing E p ∧ ∀ A : ClosurePlace, IsPlaceOver A v →
    (∀ s ∈ inertiaGroup Gal(Ω/E) A, θ s = 1) ∧
      ∃ φ : Gal(Ω/E), IsFrob A v.q φ ∧ θ φ ≠ (v.q : K)

/-- Allowing ramification at the new places does not enlarge this residual Selmer module
when their Frobenius eigenvalues differ from the residue cardinalities. -/
theorem unchanged_at_separated (S U : Set (FinPlace E)) (L : Set (Gal(Ω/E) →₀ Matrix Unit Unit K))
    (gap : separated (p := p) θ U) :
    selmerModule (lineRep θ) (S ∪ U) L K = selmerModule (lineRep θ) S L K := by
  ext c
  simp only [mem_selmerModule_iff]
  constructor
  · rintro ⟨hc,hu,hl,hcont⟩
    refine ⟨hc, ?_, hl, hcont⟩
    rintro g ⟨v,hv,A,hA,hi⟩
    by_cases hU : v ∈ U
    · obtain ⟨hp, cert⟩ := gap v hU
      obtain ⟨hθ,φ,hφ,hgap⟩ := cert A hA
      exact no_inertia_of_mismatch hc hcont hA (hA.valuation_natCast_eq_one_iff.2 hp)
        hθ hφ hgap ⟨g,hi⟩
    · exact hu _ ⟨v,fun mem ↦ mem.elim hv hU,A,hA,hi⟩
  · rintro ⟨hc,hu,hl,hcont⟩
    exact ⟨hc,fun g ⟨v,hv,A,hA,hi⟩ ↦ hu g ⟨v,fun hs ↦ hv (Or.inl hs),A,hA,hi⟩,hl,hcont⟩

omit [Fact p.Prime] in
/-- When a cubic inertia element has nontrivial scalar, a kernel-inertia element has zero
cocycle value. The affine inertia image is cyclic because its exponent divides 3p and both
factors are units at this place. -/
theorem no_kernel_inertia {v : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (away : A.valuation (3*p : ℕ) = 1) (cubic : ∀ g, θ g ^ 3 = 1) (lcθ : IsLocallyConstant θ)
    {c : Gal(Ω/E) → Unit → K} (hc : ∀ g h, c (g*h) = c g + lineRep θ g • c h)
    (lc : IsLocallyConstant c) (t s : inertiaGroup Gal(Ω/E) A) (detect : θ t ≠ 1) (kernel : θ s = 1) :
    c s = 0 := by
  let f := affineAction hc
  have h1 : c 1 = 0 := by simpa using hc 1 1
  have near : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → f g = 1 := by
    filter_upwards [lc.eventually_eq 1, lcθ.eventually_eq 1] with g hg hθ _
    apply Equiv.ext
    intro x
    simp [f,affineAction_apply,hg,h1,lineRep_scalar,hθ]
  have kill (g : Gal(Ω/E)) (_ : g ∈ inertiaGroup Gal(Ω/E) A) : f g ^ (3*p) = 1 := by
    rw [← map_pow]
    apply Equiv.ext
    intro x
    change affineAction hc (g^(3*p)) x = x
    have trivial : lineRep θ (g^3) = 1 := by rw [lineRep_scalar,map_pow,cubic g,one_smul]
    have vanish : p • c (g^3) = 0 := funext fun i ↦ by
      change p • (c (g^3) i) = 0
      rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p p).2 dvd_rfl, zero_mul]
    rw [pow_mul,affineAction_apply,cocycle_power_of_trivial hc trivial,vanish,zero_add,
      map_pow,trivial,one_pow,one_smul]
  obtain ⟨a,ha⟩ := (hA.tame_inertia f near away kill t).1
  obtain ⟨b,hb⟩ := (hA.tame_inertia f near away kill s).1
  have commute : f (t*s : Gal(Ω/E)) = f (s*t : Gal(Ω/E)) := by
    rw [map_mul,map_mul,ha,hb,← pow_add,← pow_add,Nat.add_comm]
  have at0 (g : Gal(Ω/E)) : f g 0 = c g := by
    change affineAction hc g 0 = _
    rw [affineAction_apply, smul_zero, add_zero]
  have eq := (at0 _).symm.trans ((congrArg (fun P : Equiv.Perm (Unit → K) ↦ P 0) commute).trans (at0 _))
  rw [hc,hc, lineRep_scalar, lineRep_scalar, kernel,one_smul,one_smul,smul_assoc,one_smul,
    add_comm (c s),add_right_inj] at eq
  funext i
  have hi := congrFun eq i
  have diff : (θ t-1)*c s i = 0 := by rw [sub_mul,one_mul,sub_eq_zero]; exact hi
  exact (mul_eq_zero.1 diff).resolve_left (sub_ne_zero.2 detect)

end New.Selmer.DatumAudit
