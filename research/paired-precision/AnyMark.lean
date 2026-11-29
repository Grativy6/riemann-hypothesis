import ActualTwoPrime

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete

open Function NumberField Multiplicative Matrix.Module New.Selmer.CriticalDepth New.Selmer.CriticalDepth.Seven
open Principal New.Selmer.ClassTransfer.Sextic.Ray.Action Both
open scoped Classical NumberField New.Selmer.DatumAudit.Cubic

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide
private local instance : Algebra E Ω := (Ω.fieldEmb E).toAlgebra

variable {O : CoeffRing 17} {S : Finset (FinPlace E)} {γ₀ : Gal(Ω/E)}
  (T : SelmerDatum 17 S γ₀ O.val Unit) (e : SourceRing →+* O.val)
  (rho : T.ρ = DatumAudit.lineRep (e.toMonoidHom.comp character))
  (marker : character T.γ = xi) {v5 : FinPlace E} (five : v5 ∈ placesDividing E 5)
  (shape : S = insert v5 (placesDividing E 17).toFinite.toFinset) (strict : ∀ w, T.Z w = ⊥)

def markedRead {v : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A v) :
    ModuleAt T →ₗ[O.val] (Bool × Unit → Level O) :=
  (evalConjPair hA.tameGenerator).comp (ModuleAt T).subtype

/-- A zero pair at one closure place propagates to all inertia groups above the rational prime.
The comparison uses only the two conjugate base places and unramifiedness there. -/
theorem zero_on_support_of_pair (s : Site) {v : FinPlace E} {A : ClosurePlace}
    (hA : IsPlaceOver A v) (hv : v ∈ placesDividing E s.q)
    (ur : ∀ w ∈ placesDividing E s.q, ∀ g ∈ inertiaAbove {w}, T.ρ g = 1)
    {c : Gal(Ω/E) → Unit → Level O} (hc : c ∈ ModuleAt T)
    (quiet : ∀ b, c (idOrConjInv b hA.tameGenerator) = 0) :
    ∀ w ∈ placesDividing E s.q, ∀ g ∈ inertiaAbove {w}, c g = 0 := by
  intro w hw g hg
  have not17 : v ∉ placesDividing E 17 := fun h ↦ (show ¬s.q ∣ 17 by cases s <;> decide)
    ((v.natCast_mem_iff_dvd (p := s.q) hv).1 h)
  have ann (a : Level O) : 17 ^ 2 • a = 0 := by
    change (289 : ℕ) • a = 0
    rw [nsmul_eq_mul]
    change (289 : Level O) * a = 0
    rw [level_kills, zero_mul]
  obtain ⟨bit, _, _, detect⟩ := exists_conj_side_detects ann hA not17 (ur w hw) (quadratic_pair hv hw)
  exact ((detect c hc (quiet bit)).1 g hg)

include rho marker five shape strict in
/-- At either prime, either base orientation and every closure place give coordinates on the full
untied module. Only the pair's kernel is transported; no equality of the numerical readings is used. -/
theorem marked_bijective (s : Site) {v : FinPlace E} {A : ClosurePlace}
    (hA : IsPlaceOver A v) (hv : v ∈ placesDividing E s.q) :
    Bijective (markedRead T hA) := by
  let reference := readoutEquiv T e rho marker five shape strict s
  have inj : Injective (markedRead T hA) := by
    apply LinearMap.ker_eq_bot.1
    apply eq_bot_iff.2
    intro c hc
    have quiet (b : Bool) : c.val (idOrConjInv b hA.tameGenerator) = 0 := by
      funext i
      exact congrFun (LinearMap.mem_ker.1 hc) (b,i)
    have ur (w : FinPlace E) (hw : w ∈ placesDividing E s.q) :
        ∀ g ∈ inertiaAbove {w}, T.ρ g = 1 := by
      rintro g ⟨w', rfl, hlocal⟩
      have away : w' ∉ T.places := fun h ↦ outside_support_prime five shape s hw (T.subset h)
      exact T.unramified g ⟨w', away, hlocal⟩
    have van := zero_on_support_of_pair T s hA hv ur c.property quiet
    have same : reference c = 0 := by
      funext pos
      obtain ⟨b, i⟩ := pos
      have atPrime := base_above (slot s)
      have hu := idOrConjInv_mem_inertiaAbove (lies (slot s)) (lies (slot s)).tameGenerator.property
        (S := placesDividing E s.q) ⟨atPrime, star_mem_placesDividing.2 atPrime⟩ b
      obtain ⟨w, hw, A', hA', hg⟩ := hu
      exact congrFun (van w hw _ ⟨w, rfl, A', hA', hg⟩) i
    exact (Submodule.mem_bot O.val).2 (reference.injective (same.trans reference.map_zero.symm))
  let : NeZero ((17 : O.val) ^ 2) := ⟨by norm_num⟩
  let : Finite (ModuleAt T) := Finite.of_equiv _ reference.symm.toEquiv
  exact ⟨inj, (Finite.injective_iff_surjective_of_equiv reference.toEquiv).mp inj⟩

def sideRead {v : FinPlace E} {A : ClosurePlace} (hA : IsPlaceOver A v) (b : Bool) :
    ModuleAt T →ₗ[O.val] Level O :=
  (LinearMap.proj (b, ())).comp (markedRead T hA)

include rho marker five shape strict in
/-- If only one side is tested, the other reading is a free coordinate on the kernel. -/
noncomputable def otherSideEquiv (s : Site) {v : FinPlace E} {A : ClosurePlace}
    (hA : IsPlaceOver A v) (hv : v ∈ placesDividing E s.q) (b : Bool) :
    (sideRead T hA b).ker ≃ₗ[O.val] Level O := by
  have both := marked_bijective T e rho marker five shape strict s hA hv
  let other := (sideRead T hA (!b)).comp (sideRead T hA b).ker.subtype
  apply LinearEquiv.ofBijective other
  constructor
  · intro x y h
    have hx : markedRead T hA x.val (b, ()) = 0 := x.property
    have hy : markedRead T hA y.val (b, ()) = 0 := y.property
    apply Subtype.ext
    apply both.1
    funext j
    obtain ⟨bit, ⟨⟩⟩ := j
    rcases Bool.eq_or_eq_not bit b with same | flip
    · rw [same]
      exact hx.trans hy.symm
    · rw [flip]
      exact h
  · intro t
    let input (p : Bool × Unit) : Level O := if p.1 = b then 0 else t
    obtain ⟨x, hx⟩ := both.2 input
    have zero : sideRead T hA b x = 0 := by
      change markedRead T hA x (b, ()) = 0
      simp [hx, input]
    refine ⟨⟨x, zero⟩, ?_⟩
    change markedRead T hA x (!b, ()) = t
    rw [hx]
    exact ite_eq_right (Bool.eq_not_iff.mp rfl)

include rho marker five shape strict in
/-- A single imposed slope zero kills the whole named module at either support prime, for
any closure place over either base orientation. Other ties and the character slot are arbitrary. -/
theorem zero_tie_on_module {ι : Type} {q : ℕ} {R J : Finset (FinPlace E)}
    {data : FinPlace E → AuxPrimeData E q × (ι → O.val)} (i : ι) {v : FinPlace E}
    (s : Site) (above : v ∈ placesDividing E s.q) (member : v ∈ J)
    (place : IsPlaceOver (data v).1.place v) (gen : place.tameGenerator.val = (data v).1.tameGenerator)
    (zero : (data v).2 i = 0) :
    ModuleAt T ⊓ T.tiedSelmer R J data i ((17 : O.val)^2) = ⊥ := by
  apply eq_bot_iff.2
  rintro c ⟨mem, tied⟩
  let x : ModuleAt T := ⟨c, mem⟩
  have eq : markedRead T place x = 0 := by
    funext p
    obtain ⟨b, j⟩ := p
    have read := (Hearthline.SelmerTies.tied_iff (data := data) T R J i ((17 : O.val)^2) c).1 tied
    have hv := read.2 v member b
    rw [zero, zero_smul] at hv
    change c (idOrConjInv b place.tameGenerator) j = 0
    rw [gen]
    exact congrFun hv j
  have vanish := (marked_bijective T e rho marker five shape strict s place above).1
    (eq.trans (markedRead T place).map_zero.symm)
  exact (Submodule.mem_bot O.val).2 (congrArg Subtype.val vanish)

include rho marker five shape strict in
/-- For a complete admissible tuple, a distinguished prime over either rational support
already suffices on every ramification allowance contained in the named one. -/
theorem distinguished_zero {ι : Type} {V : ι → Gal(Ω/E) → Prop} {W : Set (Gal(Ω/E))}
    {N : ℕ} {v : FinPlace E} {J R : Finset (FinPlace E)}
    {data : FinPlace E → AuxPrimeData E (17 ^ N) × (ι → O.val)}
    (hJ : IsTiedPrimes 17 S V W N v J data) (i : ι) (s : Site) (hv : v ∈ placesDividing E s.q)
    (hR : (unionWithConj T.places R : Set (FinPlace E)) ⊆ support T) :
    T.tiedSelmer R J data i ((17 : O.val)^2) = ⊥ := by
  have aux := hJ.isAuxPrimeDataAt v hJ.first_mem
  have cut := zero_tie_on_module T e rho marker five shape strict (R := R) i s hv hJ.first_mem
    aux.isPlaceOver aux.tame_gen.2.2 (congrFun hJ.first_slope i)
  have inc : T.tiedSelmer R J data i ((17 : O.val)^2) ≤ ModuleAt T := by
    intro c hc
    obtain ⟨law, unr, rel, lc⟩ := mem_selmerModule_iff.1
      ((Hearthline.SelmerTies.tied_iff (data := data) T R J i ((17 : O.val)^2) c).1 hc).1
    refine mem_selmerModule_iff.2 ⟨law, ?_, rel, lc⟩
    rintro g ⟨w, hw, A, ha, hg⟩
    exact unr g ⟨w, fun h ↦ hw (hR h), A, ha, hg⟩
  simpa only [inf_eq_right.mpr inc] using cut

/-- Exactly the first two nonzero 17-adic depths pass the norm-congruence field of an
auxiliary record at these rational primes, for either orientation of the base place. -/
theorem norm_depth_iff (s : Site) {v : FinPlace E} (hv : v ∈ placesDividing E s.q) (N : ℕ) :
    v.q ≡ 1 [MOD 17 ^ N] ↔ N ≤ 2 := by
  have norm : v.q = s.q := by
    rcases quadratic_pair (base_above (slot s)) hv with rfl | rfl
    · exact base_norm (slot s)
    · simpa using base_norm (slot s)
  rw [norm]
  have two : s.q ≡ 1 [MOD 17 ^ 2] := by cases s <;> decide
  have three : ¬s.q ≡ 1 [MOD 17 ^ 3] := by cases s <;> decide
  constructor
  · intro h
    by_contra! more
    exact three (h.of_dvd (pow_dvd_pow 17 more))
  · exact fun h ↦ two.of_dvd (pow_dvd_pow 17 h)

end New.Selmer.ClassTransfer.Sextic.Ray.Selection.Complete
