import GlobalReading

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open NumberField Function Valued Multiplicative New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

abbrev Slots := Bool × Fin 3

/-- Put the rational prime in the chosen slots and one everywhere else. -/
def block (s : Site) (tags : Finset Slots) : (𝔸f F)ˣ := ∏ x ∈ tags, rationalAt (s,x)

def divisorAt (s : Site) (tags : Finset Slots) (t : Site) (x : Slots) : ℕ :=
  if s=t ∧ x ∈ tags then t.q else 1

theorem divisor_ne_zero (s : Site) (tags : Finset Slots) (t : Site) (x : Slots) :
    divisorAt s tags t x ≠ 0 := by
  unfold divisorAt
  split_ifs <;> simp [(Fact.out : Nat.Prime t.q).ne_zero]

theorem block_value (s : Site) (tags : Finset Slots) (t : Site) (x : Slots) :
    (ideleAt (namedPlace (t,x)) (block s tags)).val =
      (divisorAt s tags t x : LocField (namedPlace (t,x))) := by
  classical
  rw [block,map_prod]
  change Units.coeHom _ (∏ a ∈ tags, ideleAt (namedPlace (t,x)) (rationalAt (s,a))) = _
  rw [map_prod]
  change (∏ a ∈ tags, (ideleAt (namedPlace (t,x)) (rationalAt (s,a))).val) = _
  simp_rw [single_value]
  by_cases eq : s=t
  · subst t
    by_cases mem : x ∈ tags
    · rw [Finset.prod_eq_single x]
      · simp [divisorAt,mem]
      · intro a _ ne
        simp [ne]
      · exact fun absent ↦ (absent mem).elim
    · rw [Finset.prod_eq_one (fun a ha ↦ by
        have ne : a ≠ x := fun same ↦ mem (same ▸ ha)
        simp [ne])]
      simp [divisorAt,mem]
  · simp [eq,divisorAt]

theorem block_away (s : Site) (tags : Finset Slots) (w : FinPlace F) (away : w ∉ placesDividing F s.q) :
    ideleAt w (block s tags) = 1 := by
  rw [block,map_prod]
  apply Finset.prod_eq_one
  intro a _
  have ne : w ≠ namedPlace (s,a) := fun eq ↦ away (eq.symm ▸ named_divides (s,a))
  exact ideleAt_locIdele_of_ne ne _

private def globalNat (n : ℕ) (nz : n≠0) : Fˣ := Units.mk0 (n : F) (Nat.cast_ne_zero.2 nz)

theorem block_input (s : Site) (tags : Finset Slots) (t : Site) (b : Bool) (j : Fin 3) :
    (t.input (t.embedding (assignment b j)) (block s tags)).val = (divisorAt s tags t (b,j) : ℚ_[t.q]) := by
  let e := t.embedding (assignment b j)
  let n := divisorAt s tags t (b,j)
  let y := globalNat n (divisor_ne_zero s tags t (b,j))
  have eq : t.input e (block s tags) = t.input e (principalIdele y) := by
    apply t.same_input_at e
    apply Units.ext
    change (ideleAt (namedPlace (t,b,j)) (block s tags)).val = algebraMap F _ (n:F)
    rw [block_value,map_natCast]
  change (t.input e (block s tags)).val=_
  rw [eq,t.input_principal]
  exact map_natCast e _

def clearedBlock (a : Fˣ) (s : Site) (tags : Finset Slots) := principalIdele a / block s tags

theorem cleared_input (a : Fˣ) (s : Site) (tags : Finset Slots) (t : Site) (b : Bool) (j : Fin 3) :
    (t.input (t.embedding (assignment b j)) (clearedBlock a s tags)).val =
      t.embedding (assignment b j) a.val / (divisorAt s tags t (b,j) : ℚ_[t.q]) := by
  rw [clearedBlock,map_div,Units.val_div_eq_div_val,block_input,t.input_principal]
  rfl

/-- Check the global principal element away from its rational prime and only the
six split local quotients above it. This suffices to clear all finite valuations. -/
theorem cleared_block_everywhere (a : Fˣ) (s : Site) (tags : Finset Slots)
    (outside : ∀ w : FinPlace F, w ∉ placesDividing F s.q → v (algebraMap F (LocField w) a.val)=1)
    (locals : ∀ (b : Bool) (j : Fin 3), ∃ z : ℤ_[s.q]ˣ, s.embedding (assignment b j)
      (a.val/(divisorAt s tags s (b,j):F))=(z.val : ℚ_[s.q])) :
    clearedBlock a s tags ∈ idelesUnitOff (∅ : Set (FinPlace F)) := by
  apply mem_idelesUnitOff.2
  intro w _
  change v (ideleAt w (clearedBlock a s tags)).val = 1
  by_cases above : w ∈ placesDividing F s.q
  · obtain ⟨b,j,rfl⟩ := position_of_divides s above
    obtain ⟨z,hz⟩ := locals b j
    have unit := s.transported_unit (s.embedding (assignment b j)) _ z hz
    have val : (ideleAt (namedPlace (s,b,j)) (clearedBlock a s tags)).val =
        algebraMap F (LocField (namedPlace (s,b,j))) (a.val/(divisorAt s tags s (b,j):F)) := by
      rw [clearedBlock,map_div,Units.val_div_eq_div_val,block_value,map_div₀,map_natCast]
      rfl
    rw [val]
    exact unit
  · rw [clearedBlock,map_div,block_away s tags w above,div_one]
    exact outside w above

theorem unit_away_of_product (s : Site) (a c : 𝓞 F) (prod : a*c=(s.q:𝓞 F))
    (w : FinPlace F) (away : w ∉ placesDividing F s.q) :
    v (algebraMap F (LocField w) (algebraMap (𝓞 F) F a)) = 1 := by
  change (s.q:𝓞 F) ∉ w.asIdeal at away
  have no : a ∉ w.asIdeal := fun h ↦ away (prod ▸ w.asIdeal.mul_mem_right c h)
  rw [v_algebraMap_eq_valuation]
  exact (w.valuation_eq_one_iff_notMem (K:=F)).2 no

variable {A : Type*} [CommRing A] [TopologicalSpace (Multiplicative A)] [DiscreteTopology (Multiplicative A)]

/-- Principality forces the sum of the chosen global prime readings from the
normalized tuple, once that tuple is known to consist of units. -/
theorem block_equation (k : ZMod 289 →+* A) (ξ : A) (t : Site → Bool → A)
    (μ : character.ker →* Multiplicative A) (h : Fits k ξ t μ) (a : Fˣ) (s : Site) (tags : Finset Slots)
    (unit : clearedBlock a s tags ∈ idelesUnitOff (∅ : Set (FinPlace F))) :
    (∑ p ∈ tags, singleUniformizer μ h.1 s p.1 p.2) =
      -(productReading (localReadings k ξ t) (clearedBlock a s tags)).toAdd := by
  have hv := idelesUnitOff_mono (Set.empty_subset S17) unit
  have inv : globalRead μ h.1 (clearedBlock a s tags) = (globalRead μ h.1 (block s tags))⁻¹ := by
    change globalRead μ h.1 (principalIdele a / block s tags) = _
    rw [map_div,read_principal,one_div]
  have negated : -(globalRead μ h.1 (block s tags)).toAdd =
      (productReading (localReadings k ξ t) (clearedBlock a s tags)).toAdd :=
    (congrArg Multiplicative.toAdd inv.symm).trans
      (congrArg Multiplicative.toAdd (read_allowed k ξ t μ h ⟨clearedBlock a s tags,hv⟩))
  calc _ = (globalRead μ h.1 (block s tags)).toAdd := by
             simp only [block,map_prod,toAdd_prod,singleUniformizer]
       _ = _ := neg_eq_iff_eq_neg.1 negated

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
