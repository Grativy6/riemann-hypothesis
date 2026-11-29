import SplitPlaces
import CompatiblePair

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray

open Function NumberField Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

abbrev Position := Site × (Bool × Fin 3)

def namedPlace (v : Position) : FinPlace F := (v.1.component v.2).val

theorem named_divides (v : Position) : namedPlace v ∈ placesDividing F v.1.q :=
  v.1.above_divides _

theorem named_injective : Injective namedPlace := by
  rintro ⟨s,a⟩ ⟨u,b⟩ h
  have hs := named_divides (s,a)
  have hu := named_divides (u,b)
  rw [← h] at hu
  have vals := ((namedPlace (s,a)).natCast_prime_mem_iff_eq (p:=s.q) (q:=u.q) hs).1 hu
  have eq : s=u := (by decide : Injective Site.q) vals
  subst u
  exact Prod.ext rfl (s.component_injective (Subtype.ext h))

theorem Site.gen_pos (s : Site) : 0 < s.generator := by cases s <;> decide

def Site.fieldGenerator (s : Site) : Fˣ :=
  Units.mk0 (s.generator:F) (Nat.cast_ne_zero.2 s.gen_pos.ne')

/-- One selected place receives the rational generator of its residue logarithm.
All other local components are one. -/
def probeUnit (v : Position) : (𝔸f F)ˣ := locIdele (namedPlace v)
  (Units.map (algebraMap F (LocField (namedPlace v))).toMonoidHom v.1.fieldGenerator)

theorem probe_allowed (v : Position) : probeUnit v ∈ idelesUnitOff S17 := by
  apply mem_idelesUnitOff.2
  intro w _
  change Valued.v (ideleAt w (probeUnit v)).val = 1
  by_cases h : w=namedPlace v
  · subst w
    rw [probeUnit,ideleAt_locIdele]
    have away : (v.1.generator : 𝓞 F) ∉ (namedPlace v).asIdeal := fun hm ↦
      (show ¬ v.1.q ∣ v.1.generator by cases v.1 <;> decide)
        (((namedPlace v).natCast_mem_iff_dvd (named_divides v)).1 hm)
    change Valued.v (algebraMap F (LocField (namedPlace v)) (algebraMap (𝓞 F) F (v.1.generator:𝓞 F))) = 1
    rw [v_algebraMap_eq_valuation]
    exact ((namedPlace v).valuation_eq_one_iff_notMem (K:=F)).2 away
  · simp [probeUnit,ideleAt_locIdele_of_ne h]

theorem Site.entry_probe (s : Site) (b : Bool) (j : Fin 3) (v : Position) :
    (s.entry b j (probeUnit v)).toAdd = if v=(s,b,j) then 1 else 0 := by
  by_cases h : v=(s,b,j)
  · subst v
    simp only [↓reduceIte]
    let e := s.embedding (assignment b j)
    have eq : s.input e (probeUnit (s,b,j)) = s.input e (principalIdele s.fieldGenerator) := by
      apply s.same_input_at e
      change ideleAt (namedPlace (s,b,j)) (probeUnit (s,b,j)) = _
      rw [probeUnit,ideleAt_locIdele]
      rfl
    change (s.localLog (s.input e (probeUnit (s,b,j)))).toAdd = 1
    rw [eq,s.input_principal]
    have val : (Units.map e.toMonoidHom s.fieldGenerator).val = ((s.generator:ℤ_[s.q]):ℚ_[s.q]) := by
      change e (s.generator:F) = _; simp
    have nz : PadicInt.toZMod (s.generator:ℤ_[s.q]) ≠ 0 := by
      rw [map_natCast]
      cases s <;> decide
    simpa only [Nat.cast_one] using s.local_log_unit _ _ val nz 1
      (by rw [map_natCast,pow_one,s.residue_of_generator])
  · simp only [h,↓reduceIte]
    let e := s.embedding (assignment b j)
    have eq : s.input e (probeUnit v) = s.input e 1 := by
      apply s.same_input_at e
      have ne : namedPlace (s,b,j) ≠ namedPlace v := named_injective.ne (Ne.symm h)
      change ideleAt (namedPlace (s,b,j)) (probeUnit v) = _
      rw [probeUnit,ideleAt_locIdele_of_ne ne,map_one]
      rfl
    change (s.localLog (s.input e (probeUnit v))).toAdd=0
    rw [eq,map_one,map_one]
    rfl

theorem probe_value {A : Type*} [CommRing A] (k : ZMod 289 →+* A)
    (ξ : A) (t : Site → Bool → A) (s : Site) (b : Bool) :
    (productReading (localReadings k ξ t) (probeUnit (s,b,0))).toAdd = t s b := by
  simp only [product_local,pairReading,MonoidHom.mul_apply,toAdd_mul,site_value,Site.entry_probe,
    Fin.sum_univ_three]
  cases s <;> cases b <;> simp [weight]

/-- A single global character fitting two sets of local data forces all four
parameters to agree. The four probes lie in the subgroup used by the ray criterion. -/
theorem recovered_parameters {A : Type*} [CommRing A] (k : ZMod 289 →+* A) (ξ : A)
    (t u : Site → Bool → A) (μ : character.ker →* Multiplicative A)
    (first : ∀ (x : idelesUnitOff S17) (g : character.ker), artinMap character.ker x.val=g →
      μ g=productReading (localReadings k ξ t) x.val)
    (second : ∀ (x : idelesUnitOff S17) (g : character.ker), artinMap character.ker x.val=g →
      μ g=productReading (localReadings k ξ u) x.val) : t=u := by
  funext s b
  let p : Position := (s,b,0)
  let x : idelesUnitOff S17 := ⟨probeUnit p,probe_allowed p⟩
  obtain ⟨g,h⟩ : ∃ g : character.ker, (g : TopologicalAbelianization character.ker) =
      artinMap character.ker x.val := QuotientGroup.mk_surjective _
  exact (probe_value k ξ t s b).symm.trans
    ((congrArg Multiplicative.toAdd ((first x g h.symm).symm.trans (second x g h.symm))).trans
      (probe_value k ξ u s b))

end New.Selmer.ClassTransfer.Sextic.Ray
