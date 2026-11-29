import IndividualReadings

namespace New.Selmer.ClassTransfer.Sextic.Ray.Principal

variable {A : Type*} [CommRing A]

/-- Coefficients at the first position of each of the four marked cycles. -/
def orbitOrigin (ξ z w : A) : Site → Bool → A
  | .first, true => (282+90*ξ)*z+(132+207*ξ)*w
  | .first, false => (192+199*ξ)*z+(214+82*ξ)*w
  | .second, true => (127+81*ξ)*z+(79+105*ξ)*w
  | .second, false => (46+208*ξ)*z+(263+184*ξ)*w

private theorem modulus (k : ZMod 289 →+* A) : (289:A)=0 := by
  simpa only [map_ofNat,map_zero] using congrArg k (show (289:ZMod 289)=0 by decide)

private theorem expanded_negative (ξ : A) (cubic : ξ^2+ξ+1=0) (c d : A) :
    negativePart ξ c d = 96*((-1-2*ξ)*d-(2+ξ)*c) := by
  unfold negativePart
  linear_combination (96*d+96*(2-ξ)*c)*cubic

/-- Every position in the individual Artin formula has these explicit coefficients. -/
theorem numeric_individual (k : ZMod 289 →+* A) (ξ : A) (cubic : ξ^2+ξ+1=0)
    (s : Site) (b : Bool) (j : Fin 3) (z w : A) :
    individual ξ s b j z w=weight ξ b j*orbitOrigin ξ z w s b := by
  unfold individual
  apply congrArg (weight ξ b j * ·)
  cases s <;> cases b
  · change negativePart ξ (185*z+57*w) (206*z+239*w) = (192+199*ξ)*z+(214+82*ξ)*w
    rw [expanded_negative ξ cubic]
    linear_combination ((-192+(-199)*ξ)*z+(-118+(-178)*ξ)*w)*modulus k
  · change (185*z+57*w)-negativePart ξ (185*z+57*w) (206*z+239*w) = (282+90*ξ)*z+(132+207*ξ)*w
    rw [expanded_negative ξ cubic]
    linear_combination ((191+(198)*ξ)*z+(117+(177)*ξ)*w)*modulus k
  · change negativePart ξ (173*z+53*w) (81*z+105*w) = (46+208*ξ)*z+(263+184*ξ)*w
    rw [expanded_negative ξ cubic]
    linear_combination ((-142+(-112)*ξ)*z+(-71+(-88)*ξ)*w)*modulus k
  · change (173*z+53*w)-negativePart ξ (173*z+53*w) (81*z+105*w) = (127+81*ξ)*z+(79+105*ξ)*w
    rw [expanded_negative ξ cubic]
    linear_combination ((142+(111)*ξ)*z+(70+(87)*ξ)*w)*modulus k

/-- The same pair and orbit-sum measurements can miss a nonzero offset in characteristic three. -/
theorem three_torsion_control :
    (∀ i j : Fin 3, ((fun _ : Fin 3 ↦ (1:ZMod 3)) i + (fun _ : Fin 3 ↦ (-1:ZMod 3)) j)=0) ∧
    (∑ _ : Fin 3, (1:ZMod 3))=0 ∧ (1:ZMod 3)≠0 := by decide

end New.Selmer.ClassTransfer.Sextic.Ray.Principal
