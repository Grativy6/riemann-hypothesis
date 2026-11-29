import PrincipalData

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open NumberField New.Selmer.CriticalDepth.Seven New.Selmer.LengthAudit.FrobeniusRows
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

def evaluate {B : Type*} [CommRing B] (g : Generator) (x : B) : B :=
  g.a + g.b * x + g.c * x^2

private def adjoint (g : Generator) : Generator :=
  let d := g.a+5*g.c
  ⟨d^2-5*g.b*(g.b+g.c), -(g.b*d-5*g.c*(g.b+g.c)), g.b^2-d*g.c⟩

/-- The first column of the adjugate is a polynomial complement to the principal element.
Multiplication gives the determinant in the cubic algebra. -/
theorem norm_identity {B : Type*} [CommRing B] (g : Generator) (x : B) (root : x^3-5*x-5=0) :
    evaluate g x * evaluate (adjoint g) x = (g.norm : B) := by
  rcases g with ⟨a,b,c⟩
  simp only [evaluate,adjoint,Generator.norm]
  push_cast
  linear_combination (((c:B)*(b^2-(a+5*c)*c))*x + b*(b^2-(a+5*c)*c) -
    c*(b*(a+5*c)-5*c*(b+c))) * root

def alphaInt (s : Site) (i : Fin 3) : 𝓞 F :=
  evaluate (coefficient s i) (intRoot (numberRoots.symm 0))

private def complement (s : Site) (i : Fin 3) : 𝓞 F :=
  (sign s i : 𝓞 F) * evaluate (adjoint (coefficient s i)) (intRoot (numberRoots.symm 0))

theorem integral_product (s : Site) (i : Fin 3) : alphaInt s i * complement s i = s.q := by
  let x := intRoot (numberRoots.symm 0)
  have root : x^3-5*x-5=0 := Subtype.ext (root_equation _)
  have norm := norm_identity (coefficient s i) x root
  have signed : (sign s i : 𝓞 F) * ((coefficient s i).norm : 𝓞 F) = (s.q : 𝓞 F) := by
    exact_mod_cast signed_norm s i
  calc _ = (sign s i : 𝓞 F) * (evaluate (coefficient s i) x * evaluate (adjoint (coefficient s i)) x) := by
             unfold alphaInt complement
             ring
       _ = _ := by rw [norm,signed]

def alpha (s : Site) (i : Fin 3) : Fˣ :=
  Units.mk0 (algebraMap (𝓞 F) F (alphaInt s i)) (by
    intro dead
    have h : alphaInt s i=0 := Subtype.ext dead
    have prod := integral_product s i
    rw [h,zero_mul] at prod
    exact (Nat.cast_ne_zero.2 (Fact.out : s.q.Prime).ne_zero) prod.symm)

theorem alpha_value (s : Site) (i : Fin 3) :
    (alpha s i).val = evaluate (coefficient s i) (Ray.root 0) := by
  change algebraMap (𝓞 F) F (evaluate _ _) = _
  simp only [evaluate,map_add,map_mul,map_pow,map_intCast]
  rfl

theorem integral_unit_off (s : Site) (i : Fin 3) (w : FinPlace F) (away : w ∉ placesDividing F s.q) :
    Valued.v (algebraMap F (LocField w) (alpha s i).val) = 1 := by
  change (s.q : 𝓞 F) ∉ w.asIdeal at away
  have nonmem : alphaInt s i ∉ w.asIdeal := fun h ↦ away ((integral_product s i) ▸ w.asIdeal.mul_mem_right _ h)
  rw [v_algebraMap_eq_valuation]
  exact (w.valuation_eq_one_iff_notMem (K:=F)).2 nonmem

theorem alpha_at (s : Site) (i : Fin 3) (t : Site) (b : Bool) (j : Fin 3) :
    t.embedding (assignment b j) (alpha s i).val =
      ((evaluate (coefficient s i) (t.liftInt j) : ℤ_[t.q]) : ℚ_[t.q]) := by
  have zero : assignment b j 0=j := by cases b <;> simp [assignment,indexAt]
  rw [alpha_value]
  simp only [evaluate,Ray.root,map_add,map_mul,map_pow,map_intCast,Site.embedding_spec,zero]
  rfl

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
