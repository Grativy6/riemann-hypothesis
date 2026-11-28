import FrobeniusRows

namespace New.Selmer.LengthAudit.FrobeniusRows

/-- In the residue coordinates Z,W of the first prime, the two further Frobenius rows
come from the principal elements at the second. -/
theorem second_frobenius (z w : ZMod 17) :
    -((8-4)*z+(13-4)*w+(14-13)*(2*z)+(7-13)*(10*z-w)) = 3*z+2*w ∧
    -((10-8)*z+(7-8)*w+(16-8)*(2*z)+(10-8)*(10*z-w)) = 13*z+3*w := by
  have hp : (17 : ZMod 17)=0 := by decide
  constructor
  · linear_combination (3*z-w)*hp
  · linear_combination (-3*z)*hp

/-- The smaller prime-field proof uses only the first prime. The two-prime test
works even when the leading exponents are arbitrary elements of the residue field. -/
theorem both_primes_detect {K : Type*} [Field K] [CharP K 17] {i j : K}
    (active : i ≠ 0 ∨ j ≠ 0) (z w : K)
    (firstZ : (9*i+14*j)*z=i*(15*z+6*w)) (firstW : (9*i+14*j)*w=i*(2*z+w))
    (secondZ : (6*i+9*j)*(2*z)=j*(3*z+2*w))
    (secondW : (6*i+9*j)*(10*z-w)=j*(13*z+3*w)) : z=0 ∧ w=0 := by
  have hp : (17 : K)=0 := (CharP.cast_eq_zero_iff K 17 17).2 dvd_rfl
  let a := 9*i+14*j
  let b := 6*i+9*j
  let D₁ := (a-15*i)*(a-i)-12*i^2
  let D₂ := (2*b-3*j)*(-b-3*j)+2*j*(10*b-13*j)
  have fwZ : D₁*z=0 := by
    unfold D₁ a
    linear_combination ((9*i+14*j)-i)*firstZ+6*i*firstW
  have fwW : D₁*w=0 := by
    unfold D₁ a
    linear_combination 2*i*firstZ+((9*i+14*j)-15*i)*firstW
  have swZ : D₂*z=0 := by
    unfold D₂ b
    linear_combination (-(6*i+9*j)-3*j)*secondZ+2*j*secondW
  have swW : D₂*w=0 := by
    unfold D₂ b
    linear_combination -(10*(6*i+9*j)-13*j)*secondZ+(2*(6*i+9*j)-3*j)*secondW
  have separate : D₁ ≠ 0 ∨ D₂ ≠ 0 := by
    by_contra! both
    have elim : j*(i+2*j)=0 := by
      dsimp [D₁,D₂,a,b] at both
      linear_combination -8*both.2+13*both.1 - (-12*i^2+75*i*j+162*j^2)*hp
    rcases mul_eq_zero.1 elim with hj | hi
    · subst j
      have first : (-60 : K)*i^2=0 := by
        dsimp [D₁,a] at both
        linear_combination both.1
      have nonzero : (-60 : K) ≠ 0 := by
        have heq : (-60 : K)=8 := by linear_combination -4*hp
        rw [heq]
        exact fun hh ↦ (by decide : ¬17∣8) ((CharP.cast_eq_zero_iff K 17 8).1 hh)
      have iz := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 first).resolve_left nonzero)
      exact active.elim (fun h ↦ h iz) (fun h ↦ h rfl)
    · have ie : i = -2*j := by linear_combination hi
      have first : (2 : K)*j^2=0 := by
        dsimp [D₁,a] at both
        rw [ie] at both
        linear_combination both.1 + 6*j^2*hp
      have jz := eq_zero_of_pow_eq_zero ((mul_eq_zero.1 first).resolve_left (show (2:K) ≠ 0 from fun hh ↦
        (by decide : ¬17∣2) ((CharP.cast_eq_zero_iff K 17 2).1 hh)))
      have iz : i=0 := by rw [ie,jz];ring
      exact active.elim (fun h ↦ h iz) (fun h ↦ h jz)
  rcases separate with h | h
  · exact ⟨(mul_eq_zero.1 fwZ).resolve_left h,(mul_eq_zero.1 fwW).resolve_left h⟩
  · exact ⟨(mul_eq_zero.1 swZ).resolve_left h,(mul_eq_zero.1 swW).resolve_left h⟩

end New.Selmer.LengthAudit.FrobeniusRows
