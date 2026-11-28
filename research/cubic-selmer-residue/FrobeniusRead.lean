import Lib.ClassField.GaloisCohomology.TameSelmerCocycles
import RankOneLocal

noncomputable section

namespace New.Selmer.DatumAudit

open Filter Matrix.Module
open scoped Classical

variable {E O n B : Type} [Field E] [EmbeddedNumberField E] [CommRing O]
  [Fintype n] [DecidableEq n] [AddCommGroup B] [Module O B]
  {ρ : Gal(Ω/E) →* Matrix n n O} {c : Gal(Ω/E) → n → B}
  (hc : ∀ g h, c (g*h) = c g + ρ g • c h)

include hc in
theorem cocycle_power_of_trivial {g : Gal(Ω/E)} (hρ : ρ g = 1) (j : ℕ) :
    c (g^j) = j • c g := by
  induction j with
  | zero => simpa using hc 1 1
  | succ j ih => simp [pow_succ,hc (g^j) g,ih,map_pow,hρ,add_nsmul]

include hc in
/-- At an unramified place for the representation, the inertia value of a continuous
cocycle lies in the eigenspace where Frobenius acts by the residue cardinality.
The integer killing the coefficients must be a unit at the place. -/
theorem frobenius_inertia {v : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A v)
    (hρ : ∀ g ∈ inertiaGroup Gal(Ω/E) A, ρ g = 1) {m : ℕ} (hm : A.valuation m = 1)
    (hB : ∀ b : B, m • b = 0) (hcont : IsLocallyConstant c)
    {φ : Gal(Ω/E)} {q : ℕ} (hφ : IsFrob A q φ) (s : inertiaGroup Gal(Ω/E) A) :
    ρ φ • c s = q • c s := by
  have h1 : c 1 = 0 := by simpa using hc 1 1
  let f := affineAction hc
  have near : ∀ᶠ g : Gal(Ω/E) in nhds 1, g ∈ inertiaGroup Gal(Ω/E) A → f g = 1 := by
    filter_upwards [hcont.eventually_eq 1] with g hg hi
    apply Equiv.ext
    intro b
    simp [f,affineAction_apply,hg,h1,hρ g hi]
  have kills (g : Gal(Ω/E)) (hi : g ∈ inertiaGroup Gal(Ω/E) A) : f g ^ m = 1 := by
    rw [← map_pow]
    apply Equiv.ext
    intro b
    have vanish : m • c g = 0 := funext fun i ↦ hB (c g i)
    change affineAction hc (g^m) b = b
    rw [affineAction_apply,cocycle_power_of_trivial hc (hρ g hi),vanish,zero_add,map_pow,hρ g hi,one_pow,one_smul]
  have conjugate := (hA.tame_inertia f near hm kills s).2 q φ hφ
  rw [← map_pow] at conjugate
  have atzero := congrArg (fun P : Equiv.Perm (n → B) ↦ P 0) conjugate
  have jump (g : Gal(Ω/E)) : f g 0 = c g := by
    change affineAction hc g 0 = c g
    rw [affineAction_apply,smul_zero,add_zero]
  have eq : c (φ * s * φ⁻¹) = c ((s : Gal(Ω/E))^q) := (jump _).symm.trans (atzero.trans (jump _))
  have undo := hc φ φ⁻¹
  rw [mul_inv_cancel,h1] at undo
  have left : c (φ * s * φ⁻¹) = ρ φ • c s := by
    rw [hc,hc,map_mul,hρ _ s.property,mul_one]
    rw [add_right_comm, ← undo,zero_add]
  exact left.symm.trans (eq.trans (cocycle_power_of_trivial hc (hρ _ s.property) q))

/-- In rank one, differing Frobenius and norm residues force the cocycle to be unramified. -/
theorem no_inertia_of_mismatch {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {θ : Gal(Ω/E) →* K} {c : Gal(Ω/E) → Unit → K}
    (hc : ∀ g h, c (g*h) = c g + lineRep θ g • c h) (hcont : IsLocallyConstant c)
    {v : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A v) (hp : A.valuation p = 1)
    (hunr : ∀ g ∈ inertiaGroup Gal(Ω/E) A, θ g = 1)
    {φ : Gal(Ω/E)} (hφ : IsFrob A v.q φ) (mismatch : θ φ ≠ (v.q : K))
    (s : inertiaGroup Gal(Ω/E) A) : c s = 0 := by
  have hu (g : Gal(Ω/E)) (hg : g ∈ inertiaGroup Gal(Ω/E) A) : lineRep θ g = 1 := by
    simp [lineRep_scalar,hunr g hg]
  have eq := frobenius_inertia hc hA hu hp (fun b : K ↦ by rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p p).2 dvd_rfl, zero_mul]) hcont hφ s
  funext i
  have val := congrFun eq i
  have gap : (θ φ - (v.q : K)) * c s i = 0 := by
    rw [sub_mul, sub_eq_zero]
    simpa [lineRep_scalar,smul_assoc,nsmul_eq_mul] using val
  exact (mul_eq_zero.1 gap).resolve_left (sub_ne_zero.2 mismatch)

end New.Selmer.DatumAudit
