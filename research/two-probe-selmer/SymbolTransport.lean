import Lib.ClassField.Global.ArtinMap

noncomputable section
namespace New.Selmer.ClassTransfer.Sextic.Ray.Action

open NumberField Module

/-- Let `e : L ≃+* K`. Suppose `j` extends `e.symm` and `j (g • z) = h • j z` for every `z`.
If the Artin symbol of `x` over `L` is the class of `h`, then the Artin symbol over `K` of
`x.map (adeleMap e.toRingHom).toMonoidHom` is the class of `g`. -/
theorem transport_class {Γ Δ K L : Type} [Group Γ] [TopologicalSpace Γ]
    [Group Δ] [TopologicalSpace Δ] [Field K] [Field L] [EmbeddedNumberField K]
    [EmbeddedNumberField L] [MulSemiringAction Γ Ω] [IsProGalois Γ K Ω]
    [MulSemiringAction Δ Ω] [IsProGalois Δ L Ω] (e : L ≃+* K)
    {x : (𝔸f L)ˣ} {g : Γ} {h : Δ} (hx : artinMap Δ x = h) (j : Ω →+* Ω)
    (hj : ∀ a : K, j (algebraMap K Ω a) = algebraMap L Ω (e.symm a))
    (hg : ∀ z : Ω, j (g • z) = h • j z) :
    artinMap Γ (x.map (adeleMap e.toRingHom).toMonoidHom) = g := by
  let : Algebra K L := e.symm.toRingHom.toAlgebra
  -- The degree-one norm inverts the inclusion induced by the inverse isomorphism.
  have back : finAdeleIncl K L (adeleMap e.toRingHom x.val) = x.val := by
    change adeleMap e.symm.toRingHom (adeleMap e.toRingHom x.val) = x.val
    rw [adeleMap_adeleMap, show e.symm.toRingHom.comp e.toRingHom = RingHom.id L by
      ext a; exact e.symm_apply_apply a, adeleMap_id]
  have norm : x.map (adeleNorm K L) = x.map (adeleMap e.toRingHom).toMonoidHom := by
    apply Units.ext
    change adeleNorm K L x.val = adeleMap e.toRingHom x.val
    conv_lhs => rw [← back, adeleNorm_finAdeleIncl]
    rw [finrank_of_bijective_algebraMap e.symm.bijective, pow_one]
  rw [← norm]
  exact artinMap_map_adeleNorm hx j hj hg

end New.Selmer.ClassTransfer.Sextic.Ray.Action
