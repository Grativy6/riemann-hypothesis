import CharacterDirection

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

variable {A : Type*} [CommRing A]

def Normalized (r : SourceRing →+* A) (γ : Gal(Ω/E)) (μ : character.ker →* Multiplicative A)
    (z : Gal(Ω/E) → A) : Prop :=
  (∀ g h, z (g*h)=z g+r (character g)*z h) ∧ z γ=0 ∧ ∀ h : character.ker, z h.val=(μ h).toAdd

/-- The two coordinates specify the ray character; the normalization refers to
the original scalar action on the quadratic-base group. -/
def Realizes (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E)) (a b : A)
    (z : Gal(Ω/E) → A) : Prop :=
  ∃ (t : Site → Bool → A) (μ : character.ker →* Multiplicative A),
    Z t .first=a ∧ W (aligned r γ) t .first=b ∧ Matches k (aligned r γ) t μ ∧ Normalized r γ μ z

/-- Each pair of first-prime coordinates gives exactly one normalized cocycle
in this ray family over the quadratic base. -/
theorem realizes_unique (k : ZMod 289 →+* A) (r : SourceRing →+* A)
    (γ : Gal(Ω/E)) (marker : character γ=xi) (a b : A) : ∃! z, Realizes k r γ a b z := by
  let : TopologicalSpace (Multiplicative A) := ⊥
  let : DiscreteTopology (Multiplicative A) := ⟨rfl⟩
  obtain ⟨cubic,scalar⟩ := aligned_weight r γ marker
  obtain ⟨⟨t,μ⟩,⟨ha,hb,hμ⟩,only⟩ := two_free k _ cubic a b
  have build := (normalized_iff_discrepancy k r γ marker _ cubic t μ hμ.2).2
    (fun h ↦ by rw [scalar,sub_self,zero_mul])
  obtain ⟨z,hz,unique⟩ := build
  refine ⟨z,⟨t,μ,ha,hb,hμ.2,hz⟩,?_⟩
  rintro z' ⟨t',μ',a',b',m',hz'⟩
  have eq := only (t',μ') ⟨a',b',fits_of_matches k _ t' μ' m'⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact unique z' hz'

/-- Conversely the actual restriction and its four named unit probes recover
the coordinates from the resulting cocycle. -/
theorem coordinates_of_same (k : ZMod 289 →+* A) (r : SourceRing →+* A) (γ : Gal(Ω/E))
    {a b c d : A} {z : Gal(Ω/E) → A} (one : Realizes k r γ a b z)
    (two : Realizes k r γ c d z) : a=c ∧ b=d := by
  obtain ⟨t,μ,ha,hb,hμ,res⟩ := one
  obtain ⟨t',ν,hc,hd,hν,rest⟩ := two
  have eq : μ=ν := by
    ext h
    exact (res.2.2 h).symm.trans (rest.2.2 h)
  subst ν
  obtain rfl := recovered_parameters k _ t t' μ hμ hν
  exact ⟨ha.symm.trans hc,hb.symm.trans hd⟩

/-- At the actual local idele of the chosen residue generator the single
Galois reading recovers the matching parameter. -/
theorem probe_class (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ) (s : Site) (b : Bool) :
    ∃ h : character.ker, artinMap character.ker (probeUnit (s,b,0))=h ∧ (μ h).toAdd=t s b := by
  let p : Position := (s,b,0)
  obtain ⟨h,e⟩ : ∃ h : character.ker, (h : TopologicalAbelianization character.ker)=
      artinMap character.ker (probeUnit p) := QuotientGroup.mk_surjective _
  exact ⟨h,e.symm,(congrArg Multiplicative.toAdd (m ⟨_,probe_allowed p⟩ h e.symm)).trans
    (probe_value k ξ t s b)⟩

/-- For a genuinely opposite cubic scalar the discrepancy is a unit, including
over coefficient rings with nilpotents. Only the zero restriction can extend. -/
theorem opposite_kills_image (k : ZMod 289 →+* A) (r : SourceRing →+* A)
    (γ : Gal(Ω/E)) (marker : character γ=xi) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (opposite : weight ξ false (step γ)=(r xi)^2)
    (t : Site → Bool → A) (μ : character.ker →* Multiplicative A) (m : Matches k ξ t μ)
    {z : Gal(Ω/E) → A} (hz : Normalized r γ μ z) : ∀ h, (μ h).toAdd=0 := by
  have c : (r xi)^2+r xi+1=0 := by simpa using congrArg r xi_poly
  have killed : (289:A)=0 := by
    simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)
  have inv : (96*((r xi)^2-r xi))*((r xi)^2-r xi)=1 := by
    linear_combination (96*(r xi)^2-288*r xi+288)*c-killed
  intro h
  have test := (NormalizedReturn.conjugation_necessary character r.toMonoidHom μ z hz.1 hz.2.2 γ h).symm
  rw [character_forward k ξ cubic t μ m,opposite] at test
  have diff : ((r xi)^2-r xi)*(μ h).toAdd=0 := by
    change r (character γ)*(μ h).toAdd=(r xi)^2*(μ h).toAdd at test
    rw [marker] at test
    linear_combination -test
  calc (μ h).toAdd = ((96*((r xi)^2-r xi))*((r xi)^2-r xi))*(μ h).toAdd := by rw [inv,one_mul]
       _ = 0 := by rw [mul_assoc,diff,mul_zero]

end New.Selmer.ClassTransfer.Sextic.Ray.Action
