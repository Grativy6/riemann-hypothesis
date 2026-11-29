import LocalCoefficient
import New.Congruences.Selmer.Untied

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection

open Filter NumberField Multiplicative Matrix.Module
open scoped Classical Topology NumberField

/-- For a tame quotient of exponent q, a character sending a tame generator to
additive one gives the exponent of every inertia element, modulo q. The target
of the other homomorphism need only be a monoid. -/
theorem power_from_selector {K M : Type} [Field K] [EmbeddedNumberField K] [Monoid M]
    {v : FinPlace K} {P : ClosurePlace} (atP : IsPlaceOver P v) (q : ℕ)
    (unit : P.valuation (q:Ω)=1) (χ : Gal(Ω/K) →* Multiplicative (ZMod q))
    (nearχ : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) P → χ g=1)
    {τ : inertiaGroup Gal(Ω/K) P} (generator : IsTameGenerator τ) (marked : χ τ=ofAdd 1)
    (f : Gal(Ω/K) →* M)
    (near : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) P → f g=1)
    (exponent : ∀ g ∈ inertiaGroup Gal(Ω/K) P, f g^q=1) (i : inertiaGroup Gal(Ω/K) P) :
    f i=f τ^((χ i).toAdd.val) := by
  let : NeZero q := ⟨fun h ↦ by simp [h] at unit⟩
  let both := f.prod χ
  have localOne : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) P → both g=1 := by
    filter_upwards [near,nearχ] with g hf hχ hi
    exact Prod.ext (hf hi) (hχ hi)
  have kill (g : Gal(Ω/K)) (hi : g ∈ inertiaGroup Gal(Ω/K) P) : both g^q=1 := by
    refine Prod.ext (exponent g hi) ?_
    change (χ g)^q=1
    apply Multiplicative.toAdd.injective
    change q • (χ g).toAdd=0
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  obtain ⟨n,eq⟩ := (atP.exists_eq_pow_and_apply_conj_eq_pow generator both localOne unit kill i).1
  have F : f i=f τ^n := congrArg Prod.fst eq
  have C : χ i=χ τ^n := congrArg Prod.snd eq
  have value : (χ i).toAdd=(n : ZMod q) := by
    rw [C,marked,toAdd_pow]
    simp [nsmul_eq_mul]
  have residue : (χ i).toAdd.val=n%q := by rw [value,ZMod.val_natCast]
  rw [F,residue]
  conv_lhs => rw [←Nat.mod_add_div n q,pow_add,pow_mul,exponent τ.val τ.property,one_pow,mul_one]

/-- The action of a locally constant cocycle on unramified inertia is a
translation. The selector therefore compares its value on any inertia element
with the value at the chosen tame generator. -/
theorem cocycle_from_selector {K R n B : Type} [Field K] [EmbeddedNumberField K]
    [CommRing R] [Fintype n] [DecidableEq n] [AddCommGroup B] [Module R B]
    {ρ : Gal(Ω/K) →* Matrix n n R} {c : Gal(Ω/K) → n → B}
    (hc : ∀ g h, c (g*h)=c g+ρ g • c h) (lc : IsLocallyConstant c)
    {v : FinPlace K} {P : ClosurePlace} (atP : IsPlaceOver P v)
    (trivial : ∀ g ∈ inertiaGroup Gal(Ω/K) P, ρ g=1) (q : ℕ) (unit : P.valuation (q:Ω)=1)
    (ann : ∀ b : B, q • b=0) (χ : Gal(Ω/K) →* Multiplicative (ZMod q))
    (nearχ : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) P → χ g=1)
    {τ : inertiaGroup Gal(Ω/K) P} (generator : IsTameGenerator τ) (marked : χ τ=ofAdd 1)
    (i : inertiaGroup Gal(Ω/K) P) : c i=(χ i).toAdd.val • c τ := by
  have h_one : c 1=0 := by simpa using hc 1 1
  have near : ∀ᶠ g : Gal(Ω/K) in nhds 1, g ∈ inertiaGroup Gal(Ω/K) P → affineAction hc g=1 := by
    filter_upwards [lc.eventually_eq 1] with g eq hi
    exact Equiv.ext fun a ↦ by simp [affineAction_apply,eq,h_one,trivial g hi]
  have action (g : Gal(Ω/K)) (hg : g ∈ inertiaGroup Gal(Ω/K) P) (m : ℕ) (a : n → B) :
      (affineAction hc g^m) a=a+m • c g := by
    rw [affineAction_pow_apply hc (α:=1) (by simpa using trivial g hg)]
    simp [Nat.cast_smul_eq_nsmul]
  have kill (g : Gal(Ω/K)) (hg : g ∈ inertiaGroup Gal(Ω/K) P) : affineAction hc g^q=1 := by
    ext a j
    simpa [Pi.smul_apply,ann] using congrFun (action g hg q a) j
  have eq := power_from_selector atP q unit χ nearχ generator marked (affineAction hc) near kill i
  have atZero := DFunLike.congr_fun eq (0:n→B)
  simpa only [action τ.val τ.property,zero_add,affineAction_apply,smul_zero,add_zero] using atZero

end New.Selmer.ClassTransfer.Sextic.Ray.Selection
