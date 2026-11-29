import GlobalReading

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

open NumberField Polynomial New.Selmer.CriticalDepth.Seven
open scoped Classical NumberField

private local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
private local instance : PrimeSevenModEight 7 where mod_eight := by decide

/-- Use the alternating product to choose one quadratic orientation at both primes. -/
def orientedOmega : F := (5-delta)/10

theorem omega_relation : orientedOmega^2-orientedOmega+2=0 := by
  unfold orientedOmega
  field_simp
  linear_combination delta_square

theorem omega_options :
    orientedOmega=algebraMap E F (QuadField.betaK 7:E) ∨
    orientedOmega=1-algebraMap E F (QuadField.betaK 7:E) := by
  rcases one_global_sign with same|opposite
  · right
    simp only [orientedOmega,same,QuadField.coe_betaK,map_div₀,map_add,map_one,map_ofNat]
    ring
  · left
    simp only [orientedOmega,opposite,QuadField.coe_betaK,map_div₀,map_add,map_one,map_ofNat]
    ring

def integralOmega : 𝓞 F := ⟨orientedOmega,by
  refine ⟨X^2-X+2,by monicity!,?_⟩
  simpa [map_ofNat] using omega_relation⟩

def plain (s : Site) : ℕ := match s with | .first => 1361 | .second => 1713
def slope (s : Site) : ℕ := match s with | .first => 450 | .second => 1814

def quadraticElement (s : Site) : 𝓞 F := plain s + slope s*integralOmega
def quadraticComplement (s : Site) : 𝓞 F := plain s + slope s*(1-integralOmega)

theorem quadratic_norm (s : Site) : quadraticElement s * quadraticComplement s = s.q := by
  have size : (plain s)^2+(plain s)*(slope s)+2*(slope s)^2=s.q := by cases s <;> decide
  have integerSize : (plain s : 𝓞 F)^2+(plain s : 𝓞 F)*(slope s)+2*(slope s : 𝓞 F)^2=s.q := by
    exact_mod_cast size
  have omega : integralOmega^2-integralOmega+2=0 := Subtype.ext omega_relation
  unfold quadraticElement quadraticComplement
  linear_combination integerSize-(slope s : 𝓞 F)^2*omega

theorem delta_constant (t : Site) (b : Bool) (j : Fin 3) : liftedDelta t b j=liftedDelta t b 0 := by
  cases b <;> fin_cases j <;> norm_num [liftedDelta,alternating,indexAt] <;>
    ring_nf <;> simp only [show -(1:Fin 3)=2 by decide,show -(2:Fin 3)=1 by decide] <;> ring

/-- Across a fixed orbit the actual p-adic value of the quadratic generator is constant. -/
theorem embedded_omega_constant (t : Site) (b : Bool) (j : Fin 3) :
    t.embedding (assignment b j) orientedOmega=t.embedding (assignment b 0) orientedOmega := by
  simp only [orientedOmega,map_div₀,map_sub,map_ofNat,delta_under_embedding,delta_constant t b j]

theorem plus_marker (s : Site) :
    (plain s : ZMod s.q) + slope s * (s.omegaValue:ZMod s.q) = 0 ∧
    (plain s : ZMod s.q) + slope s * (1-(s.omegaValue:ZMod s.q)) ≠ 0 := by cases s <;> decide

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
