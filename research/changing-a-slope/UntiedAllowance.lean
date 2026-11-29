import ActualReplacement

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Change

open Function NumberField Multiplicative New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit)

def noTie {q : ℕ} (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) (f : Gal(Ω/E)) :=
  T.tiedSelmer allowance ∅ (fun _ ↦ (dataAt χ f,fun _ : Unit ↦ (0:O.val))) () ((17:O.val)^2)

theorem allowance_contains_marked : v₀ ∈ allowance :=
  Finset.mem_union_left _ ((placesDividing E Site.first.q).toFinite.mem_toFinset.2 (base_above marked))

/-- The index is absent from the old tie list but present in the old ramification allowance.
A new zero-slope tie there can strictly shrink the true module. -/
theorem strict_when_already_allowed {z : Gal(Ω/E) → Level O}
    (mem : (fun g (_ : Unit) ↦ z g) ∈ ModuleAt T) {s : O.val} {f : Gal(Ω/E)}
    (passesBefore : passes z (reduce O s) f) (sees : z (lies marked).tameGenerator≠0)
    {q : ℕ} (χ : Gal(Ω/E) →* Multiplicative (ZMod q)) :
    singleAt T χ f 0 < noTie T χ f := by
  have forget {u : O.val} : singleAt T χ f u ≤ noTie T χ f := by
    intro c hc
    obtain ⟨ambient,_⟩ := (Hearthline.SelmerTies.tied_iff T _ _ _ _ c).1 hc
    apply (Hearthline.SelmerTies.tied_iff T _ _ _ _ c).2
    exact ⟨ambient,by simp⟩
  apply lt_of_le_not_ge forget
  intro back
  have admitted := (in_single_iff T mem χ f s).2 passesBefore
  have atZero := (in_single_iff T mem χ f (0:O.val)).1 (back (forget admitted))
  have direct : z (lies marked).tameGenerator=reduce O 0*z f := atZero true
  exact sees (by simpa only [map_zero,zero_mul] using direct)

theorem named_strict_zero :
    ∃ (O : CoeffRing 17) (S : Finset (FinPlace E)) (γ₀ : Gal(Ω/E))
      (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val),
      IsTorsionLevel (fun _ : Unit ↦ T) 2 ∧ T.β=0 ∧ T.ρ=DatumAudit.lineRep (e.toMonoidHom.comp character) ∧
      (17:Level O)≠0 ∧ (∃ f : Gal(Ω/E), IsFrob P₀ v₀.q f) ∧
      ∀ f : Gal(Ω/E), IsFrob P₀ v₀.q f → ∀ (q : ℕ) (χ : Gal(Ω/E) →* Multiplicative (ZMod q)),
        singleAt T χ f 0 < noTie T χ f := by
  obtain ⟨O,S,γ₀,T,e,level,beta0,rho,alive,hasF,axes⟩ := named_axes
  refine ⟨O,S,γ₀,T,e,level,beta0,rho,alive,hasF,?_⟩
  intro f hf q χ
  obtain ⟨s,_,z,_,_,mem,_,unit,_,onlyZ,_⟩ := axes f hf
  let : Nontrivial (Level O) := ⟨⟨17,0,alive⟩⟩
  exact strict_when_already_allowed T mem ((onlyZ _).2 rfl) unit.ne_zero χ

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Change
