import SecondDigit
import PrimeProbes

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open Function NumberField IsDedekindDomain Valued New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField AdicCompletionExtension

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

theorem position_of_divides (s : Site) {w : FinPlace F} (above : w ∈ placesDividing F s.q) :
    ∃ b j, namedPlace (s,b,j) = w := by
  have base : s.basePlace.asIdeal = Ideal.span {(s.q : ℤ)} := by
    change (Ideal.span {(s.q : ℤ)}).map (Rat.IsIntegralClosure.intEquiv ℤ).symm = _
    rw [Ideal.map_span];simp
  have lies : w.asIdeal.LiesOver s.basePlace.asIdeal := by
    rw [base]
    apply (Ideal.liesOver_span_iff w.isPrime.ne_top (Nat.prime_iff_prime_int.1 (Fact.out : s.q.Prime))).2
    change (s.q:𝓞 F) ∈ w.asIdeal at above
    simpa only [map_natCast] using above
  obtain ⟨⟨b,j⟩,eq⟩ := s.component_bijective.2 ⟨w,lies⟩
  exact ⟨b,j,congrArg Subtype.val eq⟩

private def naturalUnit (n : ℕ) (nz : n ≠ 0) : Fˣ := Units.mk0 (n:F) (Nat.cast_ne_zero.mpr nz)

def rationalAt (p : Position) : (𝔸f F)ˣ :=
  locIdele (namedPlace p) (Units.map (algebraMap F (LocField (namedPlace p))).toMonoidHom
    (naturalUnit p.1.q (Fact.out : Nat.Prime p.1.q).ne_zero))

/-- The rational prime in precisely the two local positions belonging to one
root residue. The remaining local components are one. -/
def markedIdele (s : Site) (i : Fin 3) : (𝔸f F)ˣ :=
  rationalAt (s,true,i)*rationalAt (s,false,i)

theorem single_value (p z : Position) :
    (ideleAt (namedPlace z) (rationalAt p)).val =
    if p=z then (p.1.q : LocField (namedPlace z)) else 1 := by
  by_cases eq : p=z
  · subst z
    rw [rationalAt,ideleAt_locIdele]
    simp only [↓reduceIte]
    exact map_natCast (algebraMap F _) _
  · rw [rationalAt,ideleAt_locIdele_of_ne (named_injective.ne (Ne.symm eq))]
    simp [eq]

theorem marked_value (s : Site) (i : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    (ideleAt (namedPlace (t,b,j)) (markedIdele s i)).val =
      (factor s i t j : LocField (namedPlace (t,b,j))) := by
  rw [markedIdele,map_mul,Units.val_mul,single_value,single_value]
  by_cases h : s=t
  · subst t
    cases b <;> by_cases k : i=j <;> simp [factor,k,Prod.ext_iff]
  · cases b <;> simp [factor,h,Prod.ext_iff]

theorem marked_away (s : Site) (i : Fin 3) (w : FinPlace F) (away : w ∉ placesDividing F s.q) :
    ideleAt w (markedIdele s i)=1 := by
  have ne (b : Bool) : w ≠ namedPlace (s,b,i) :=
    fun eq ↦ away (eq.symm ▸ named_divides (s,b,i))
  simp [markedIdele,rationalAt,ideleAt_locIdele_of_ne (ne true),ideleAt_locIdele_of_ne (ne false)]

def cleared (s : Site) (i : Fin 3) : (𝔸f F)ˣ := principalIdele (alpha s i) / markedIdele s i

private theorem cleared_value (s : Site) (i : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    (ideleAt (namedPlace (t,b,j)) (cleared s i)).val =
    algebraMap F (LocField (namedPlace (t,b,j))) ((alpha s i).val / (factor s i t j : F)) := by
  rw [cleared,map_div,Units.val_div_eq_div_val,marked_value,map_div₀,map_natCast]
  rfl

private theorem ratio_unit (s : Site) (i : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    ∃ u : ℤ_[t.q]ˣ, t.embedding (assignment b j) ((alpha s i).val / (factor s i t j : F)) =
      (u.val : ℚ_[t.q]) := by
  obtain ⟨u,eq,-⟩ := local_factor s i t j
  refine ⟨u,?_⟩
  rw [map_div₀,map_natCast,alpha_at,eq,PadicInt.coe_mul,PadicInt.coe_natCast]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (factor_nonzero s i t j))

/-- Removing the two marked rational prime factors leaves a unit at every finite
place, including the places outside the twelve readings. -/
theorem cleared_everywhere (s : Site) (i : Fin 3) :
    cleared s i ∈ idelesUnitOff (∅ : Set (FinPlace F)) := by
  apply mem_idelesUnitOff.2
  intro w _
  change v (ideleAt w (cleared s i)).val=1
  by_cases above : w ∈ placesDividing F s.q
  · obtain ⟨b,j,rfl⟩ := position_of_divides s above
    rw [cleared_value]
    obtain ⟨u,h⟩ := ratio_unit s i s b j
    exact s.transported_unit (s.embedding (assignment b j)) _ u h
  · rw [cleared,map_div,marked_away s i w above,div_one]
    exact integral_unit_off s i w above

theorem input_marked (s : Site) (i : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    (t.input (t.embedding (assignment b j)) (markedIdele s i)).val = (factor s i t j : ℚ_[t.q]) := by
  let e := t.embedding (assignment b j)
  let u := naturalUnit (factor s i t j) (factor_nonzero s i t j)
  have eq : t.input e (markedIdele s i)=t.input e (principalIdele u) := by
    apply t.same_input_at e
    apply Units.ext
    change (ideleAt (namedPlace (t,b,j)) (markedIdele s i)).val = algebraMap F _ (factor s i t j : F)
    rw [marked_value,map_natCast]
  change (t.input e (markedIdele s i)).val=_
  rw [eq,t.input_principal]
  exact map_natCast e _

/-- Every one of the weighted local entries now reads the actual unit part of the
specified principal element, after the two marked prime components have been removed. -/
theorem entry_cleared (s : Site) (i : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    (t.entry b j (cleared s i)).toAdd = (digits s t i j : ZMod 289) := by
  apply local_reading s i t b j
  rw [cleared,map_div,Units.val_div_eq_div_val,input_marked,t.input_principal]
  rfl

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
