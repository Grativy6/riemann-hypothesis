import CriticalMinors

noncomputable section

namespace New.Selmer.CriticalDepth

open Matrix

variable {K : Type*} [Field K] [CharP K 17]

def zRead (u : Fin 2 → K) := u 0+u 1
def wRead (ξ : K) (u : Fin 2 → K) := ξ*u 0+ξ^2*u 1

omit [CharP K 17] in
/-- At conjugate places the two character exponents both change sign, while the
residue cardinality stays the same. Transport the resulting two equations to Z,W. -/
theorem conjugate_pair (ξ : K) (root : ξ^2+ξ+1=0) (u v : Fin 2 → K) (a b k : K)
    (left : (a-k)*u 0=b*v 0) (right : (-a-k)*u 1=(-b)*v 1) :
    (1+2*ξ)*(a*zRead u-b*zRead v)=k*(zRead u+2*wRead ξ u) ∧
    (1+2*ξ)*(a*wRead ξ u-b*wRead ξ v)=k*(-2*zRead u-wRead ξ u) := by
  obtain ⟨changeZ,changeW⟩ := conjugate_sign ξ (u 0) (u 1) root
  unfold zRead wRead
  constructor
  · rw [← changeZ]
    linear_combination (1+2*ξ)*left - (1+2*ξ)*right
  · rw [← changeW]
    linear_combination ((1+2*ξ)*ξ)*left - ((1+2*ξ)*ξ^2)*right

/-- The four actual local equations at the two primes exclude every nonzero global
residual reading, uniformly in the three residue directions i,j,s. The quantities u,w
and f,g are the separate inertia and uniformizer readings at the two conjugate pairs. -/
theorem four_readings_zero (ξ : K) (root : ξ^2+ξ+1=0) (u w f g : Fin 2 → K) (i j s : K)
    (active : i ≠ 0 ∨ j ≠ 0 ∨ s ≠ 0)
    (nextZ : zRead w=2*zRead u) (nextW : wRead ξ w=10*zRead u-wRead ξ u)
    (firstZ : zRead f=15*zRead u+6*wRead ξ u) (firstW : wRead ξ f=2*zRead u+wRead ξ u)
    (secondZ : zRead g=3*zRead u+2*wRead ξ u) (secondW : wRead ξ g=13*zRead u+3*wRead ξ u)
    (pl : (9*i+14*j-2*s)*u 0=i*f 0) (pr : (-(9*i+14*j)-2*s)*u 1=(-i)*f 1)
    (ql : (6*i+9*j-5*s)*w 0=j*g 0) (qr : (-(6*i+9*j)-5*s)*w 1=(-j)*g 1) :
    zRead u=0 ∧ wRead ξ u=0 := by
  let D := 1+2*ξ
  have nz : D≠0 := by
    have hsq : D^2 = -3 := by unfold D;linear_combination 4*root
    intro zero
    have wrong : (3:K)=0 := by simpa [zero] using hsq.symm
    exact (by decide : ¬17∣3) ((CharP.cast_eq_zero_iff K 17 3).1 wrong)
  obtain ⟨p₁,p₂⟩ := conjugate_pair ξ root u f (9*i+14*j) i (2*s) pl pr
  obtain ⟨q₁,q₂⟩ := conjugate_pair ξ root w g (6*i+9*j) j (5*s) ql qr
  rw [firstZ] at p₁
  rw [firstW] at p₂
  rw [nextZ,nextW,secondZ] at q₁
  rw [nextZ,nextW,secondW] at q₂
  apply no_next_layer _ _ ![D*i,D*j,s]
  · intro eq
    have hi : i=0 := (mul_eq_zero.1 (congrFun eq 0)).resolve_left nz
    have hj : j=0 := (mul_eq_zero.1 (congrFun eq 1)).resolve_left nz
    have hs : s=0 := congrFun eq 2
    exact active.elim (fun h ↦ h hi) (fun h ↦ h.elim (fun h ↦ h hj) (fun h ↦ h hs))
  · funext a
    fin_cases a <;> simp only [mulVec,vec3_dotProduct,Pi.zero_apply]
    · change (-6*zRead u-6*wRead ξ u)*(D*i)+(14*zRead u)*(D*j)+(-2*zRead u-4*wRead ξ u)*s=0
      dsimp [D];linear_combination p₁
    · change (-2*zRead u+8*wRead ξ u)*(D*i)+(14*wRead ξ u)*(D*j)+(4*zRead u+2*wRead ξ u)*s=0
      dsimp [D];linear_combination p₂
    · change (12*zRead u)*(D*i)+(15*zRead u-2*wRead ξ u)*(D*j)+(-110*zRead u+10*wRead ξ u)*s=0
      dsimp [D];linear_combination q₁
    · change (60*zRead u-6*wRead ξ u)*(D*i)+(77*zRead u-12*wRead ξ u)*(D*j)+(70*zRead u-5*wRead ξ u)*s=0
      dsimp [D];linear_combination q₂

end New.Selmer.CriticalDepth
