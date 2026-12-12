import Schauder.Geometry.Sphere.Jacobi.HmAngularChartTrace
import Schauder.Geometry.Sphere.LowModes.HmRotationParallelSecondJet

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

private def hmTraceRotationLinear (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 where
  toFun v := hmRotationMode v θ
  map_add' v w := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.add_apply] <;> ring
  map_smul' c v := by
    ext j
    fin_cases j <;> simp [hmRotationMode, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem LinkAtlas.sum_hmWeightedJet_two_rotate_tangent
    (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin P.count) (a : ℕ),
      ContDiffOn ℝ a (fun p => u ((P.param i) p)) (P.param i).source)
    (i : Fin P.count) (p : Vec 2) (hp : p ∈ P.integrationCell i) :
    (∑ a : Fin 3, hmWeightedJet P (s := 2)
      (fun θ => hmRotationMode (u θ) θ) ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p) =
      hmRotationMode
        (∑ a : Fin 3, hmWeightedJet P (s := 2) u
          ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p) ((P.param i) p) := by
  have hsource : p ∈ (P.param i).source := hp.1
  rw [P.sum_hmWeightedJet_two (s := 2) (le_refl 2)
      (fun θ => hmRotationMode (u θ) θ) hp,
    P.sum_hmWeightedJet_two (s := 2) (le_refl 2) u hp]
  let R := hmTraceRotationLinear ((P.param i) p)
  have hR (v : Vec 3) : hmRotationMode v ((P.param i) p) = R v := rfl
  rw [hR, map_smul, map_sum]
  simp only [map_smul]
  apply congrArg (fun v : Vec 3 =>
    Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • v)
  refine Finset.sum_congr rfl fun I _ => ?_
  exact congrArg
    (fun v : Vec 3 => (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) • v)
    (hmChartJet_two_rotate_tangent P i u hu (hsmooth i) hsource I)

end

end Schauder
