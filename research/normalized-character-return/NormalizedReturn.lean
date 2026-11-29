import IndividualReadings

noncomputable section
namespace New.Selmer.NormalizedReturn

open Multiplicative

variable {G S A : Type*} [Group G] [CommMonoid S] [CommRing A]

def conjugate (θ : G →* S) (g : G) (k : θ.ker) : θ.ker :=
  ⟨g*k.val*g⁻¹, by
    change θ (g*k.val*g⁻¹)=1
    rw [map_mul,map_mul,k.property,mul_one,←map_mul,mul_inv_cancel,map_one]⟩

def bracket (θ : G →* S) (g γ : G) : θ.ker :=
  ⟨g*γ*g⁻¹*γ⁻¹, by
    change θ (g*γ*g⁻¹*γ⁻¹)=1
    simp only [map_mul]
    calc _ = (θ g*θ g⁻¹)*(θ γ*θ γ⁻¹) := by ac_rfl
         _ = 1 := by simp only [← map_mul,mul_inv_cancel,map_one,one_mul]⟩

/-- The commutator of a product is a product of two kernel elements. -/
theorem bracket_mul (θ : G →* S) (g h γ : G) :
    bracket θ (g*h) γ = conjugate θ g (bracket θ h γ) * bracket θ g γ := by
  apply Subtype.ext
  change (g*h)*γ*(g*h)⁻¹*γ⁻¹=(g*(h*γ*h⁻¹*γ⁻¹)*g⁻¹)*(g*γ*g⁻¹*γ⁻¹)
  group

def extend (θ : G →* S) (μ : θ.ker →* Multiplicative A) (γ : G) (u : A) (g : G) : A :=
  u*(μ (bracket θ g γ)).toAdd

/-- A conjugation-equivariant reading on the kernel extends to the normalized
scalar cocycle when one minus the scalar at the normalizing element is a unit. -/
theorem normalized_extension (θ : G →* S) (r : S →* A) (γ : G) (u : A)
    (inv : u*(1-r (θ γ))=1) (μ : θ.ker →* Multiplicative A)
    (equivariant : ∀ g k, (μ (conjugate θ g k)).toAdd=r (θ g)*(μ k).toAdd) :
    (∀ g h, extend θ μ γ u (g*h)=extend θ μ γ u g+r (θ g)*extend θ μ γ u h) ∧
    extend θ μ γ u γ=0 ∧ (∀ k : θ.ker, extend θ μ γ u k.val=(μ k).toAdd) := by
  refine ⟨?_,?_,?_⟩
  · intro g h
    simp only [extend,bracket_mul,map_mul,toAdd_mul,equivariant]
    ring
  · have diag : bracket θ γ γ=1 := by
      apply Subtype.ext
      change γ*γ*γ⁻¹*γ⁻¹=1
      group
    simp [extend,diag]
  · intro k
    have res : bracket θ k.val γ=k*conjugate θ γ k⁻¹ := by
      apply Subtype.ext
      change k.val*γ*k.val⁻¹*γ⁻¹=k.val*(γ*k.val⁻¹*γ⁻¹)
      group
    rw [extend,res,map_mul,toAdd_mul,equivariant,map_inv,toAdd_inv]
    calc _ = (u*(1-r (θ γ)))*(μ k).toAdd := by ring
         _ = _ := by rw [inv,one_mul]

/-- Normalization forces this formula even if G/ker θ has more than three elements. -/
theorem extension_unique (θ : G →* S) (r : S →* A) (γ : G) (u : A)
    (inv : u*(1-r (θ γ))=1) (μ : θ.ker →* Multiplicative A) (z : G → A)
    (coc : ∀ g h, z (g*h)=z g+r (θ g)*z h) (norm : z γ=0)
    (res : ∀ k : θ.ker, z k.val=(μ k).toAdd) : z=extend θ μ γ u := by
  funext g
  let k := bracket θ g γ
  have cancel : k.val*(γ*g)=g*γ := by
    change (g*γ*g⁻¹*γ⁻¹)*(γ*g)=g*γ
    group
  have scalar : r (θ k.val)=1 := by rw [k.property,map_one]
  have same := congrArg z cancel
  rw [coc k.val (γ*g),coc γ g,coc g γ,scalar,norm,res k] at same
  change z g=u*(μ k).toAdd
  calc z g = (u*(1-r (θ γ)))*z g := by rw [inv,one_mul]
       _ = u*(μ k).toAdd := by linear_combination -u*same

/-- In the mod-289 cubic example this division is by an explicit unit. -/
theorem cubic_inverse (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0) :
    193*(2+ξ)*(1-ξ)=1 := by
  have kill : (289:A)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
  linear_combination -193*cubic+2*kill

/-- Restricting any scalar cocycle to the original kernel forces this conjugation law. -/
theorem conjugation_necessary (θ : G →* S) (r : S →* A)
    (μ : θ.ker →* Multiplicative A) (z : G → A)
    (coc : ∀ g h, z (g*h)=z g+r (θ g)*z h)
    (res : ∀ k : θ.ker, z k.val=(μ k).toAdd) (g : G) (k : θ.ker) :
    (μ (conjugate θ g k)).toAdd = r (θ g)*(μ k).toAdd := by
  let h := conjugate θ g k
  have mul : h.val*g=g*k.val := by
    change (g*k.val*g⁻¹)*g=g*k.val
    group
  have trivial : r (θ h.val)=1 := by rw [h.property,map_one]
  have eq := congrArg z mul
  rw [coc h.val g,coc g k.val,res h,res k,trivial,one_mul] at eq
  linear_combination eq

/-- Inner conjugations preserve an abelian kernel reading. A generator of the
remaining cyclic quotient therefore supplies the entire equivariance test. -/
theorem conjugation_from_generator (θ : G →* S) (r : S →* A) (μ : θ.ker →* Multiplicative A)
    (γ : G) (cyclic : ∀ g, ∃ n : ℕ, θ (γ^n)=θ g)
    (test : ∀ h, (μ (conjugate θ γ h)).toAdd=r (θ γ)*(μ h).toAdd) (g : G) :
    ∀ h, (μ (conjugate θ g h)).toAdd=r (θ g)*(μ h).toAdd := by
  let good (a : G) := ∀ h, (μ (conjugate θ a h)).toAdd=r (θ a)*(μ h).toAdd
  have inner (a : θ.ker) : good a.val := by
    intro h
    have eq : conjugate θ a.val h=a*h*a⁻¹ := by apply Subtype.ext; rfl
    have one : θ a.val=1 := a.property
    simp only [eq,map_mul μ,map_inv μ,toAdd_mul,toAdd_inv,one,map_one,one_mul]
    abel
  have mul {a b : G} (ha : good a) (hb : good b) : good (a*b) := by
    intro h
    have eq : conjugate θ (a*b) h=conjugate θ a (conjugate θ b h) := by
      apply Subtype.ext
      change (a*b)*h.val*(a*b)⁻¹=a*(b*h.val*b⁻¹)*a⁻¹
      group
    rw [eq,ha,hb,map_mul,map_mul,mul_assoc]
  have power (n : ℕ) : good (γ^n) := by
    induction n with
    | zero => simpa only [pow_zero,Subgroup.coe_one] using inner (1:θ.ker)
    | succ n ih => rw [pow_succ];exact mul ih test
  obtain ⟨n,hn⟩ := cyclic g
  have inKer : g/(γ^n) ∈ θ.ker := by
    change θ (g/(γ^n))=1
    rw [div_eq_mul_inv,map_mul,← hn,←map_mul,mul_inv_cancel,map_one]
  simpa only [Subgroup.coe_mk,div_mul_cancel] using (mul (inner ⟨_,inKer⟩) (power n))

/-- A locally constant kernel reading gives a locally constant cocycle formula. -/
theorem extend_locallyConstant [TopologicalSpace G] [IsTopologicalGroup G]
    (θ : G →* S) (μ : θ.ker →* Multiplicative A) (γ : G) (u : A)
    (lc : IsLocallyConstant μ) : IsLocallyConstant (extend θ μ γ u) := by
  have cont : Continuous (fun g ↦ bracket θ g γ) := by
    apply Continuous.subtype_mk
    change Continuous (fun g : G ↦ g*γ*g⁻¹*γ⁻¹)
    fun_prop
  exact (lc.comp_continuous cont).comp (fun x ↦ u*x.toAdd)

open NumberField New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open scoped NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

/-- For the named sextic kernel, conjugation equivariance is necessary and
sufficient to produce the unique normalized scalar cocycle. -/
theorem sextic_iff {A : Type*} [CommRing A] (k : ZMod 289 →+* A)
    (r : SourceRing →+* A)
    (γ : Gal(Ω/E))
    (normalizer : character γ = xi)
    (μ : character.ker →* Multiplicative A) :
    (∀ h, (μ (conjugate character γ h)).toAdd =
      r (character γ)*(μ h).toAdd) ↔
    ∃! z : Gal(Ω/E) → A,
      (∀ g h, z (g*h)=z g+r (character g)*z h) ∧
      z γ=0 ∧ ∀ h : character.ker, z h.val=(μ h).toAdd := by
  let θ := character
  let ξ := r xi
  have cubic : ξ^2+ξ+1=0 := by
    simpa [ξ] using congrArg r xi_poly
  let u := 193*(2+ξ)
  have inverse : u*(1-r (θ γ))=1 := by
    dsimp only [θ]
    rw [normalizer]
    exact cubic_inverse k ξ cubic
  constructor
  · intro test
    have covers (g : Gal(Ω/E)) : ∃ n : ℕ, θ (γ^n)=θ g := by
      obtain ⟨n,_,eq⟩ := xi_primitive.eq_pow_of_pow_eq_one (value_cube g)
      exact ⟨n,by dsimp only [θ];rw [map_pow,normalizer,eq]⟩
    have law := conjugation_from_generator θ r.toMonoidHom μ γ covers test
    exact ⟨extend θ μ γ u,normalized_extension θ r.toMonoidHom γ u inverse μ law,
      fun z h ↦ extension_unique θ r.toMonoidHom γ u inverse μ z h.1 h.2.1 h.2.2⟩
  · rintro ⟨z,h,_⟩
    exact conjugation_necessary θ r.toMonoidHom μ z h.1 h.2.2 γ

open New.Selmer.ClassTransfer.Sextic.Ray
open New.Selmer.ClassTransfer.Sextic.Ray.Principal

/-- For a character matching the actual two-prime unit readings, the constructed
function is locally constant even before testing the conjugation equation. -/
theorem locallyConstant_of_matches {A : Type*} [CommRing A]
    (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    (γ : Gal(Ω/E)) (u : A) : IsLocallyConstant (extend character μ γ u) := by
  let : TopologicalSpace (Multiplicative A) := ⊥
  let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  exact extend_locallyConstant character μ γ u
    ((IsLocallyConstant.iff_continuous μ).2 (fits_of_matches k ξ t μ m).1)

end New.Selmer.NormalizedReturn
