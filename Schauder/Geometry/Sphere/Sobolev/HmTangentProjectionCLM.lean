import Schauder.Geometry.Sphere.Sobolev.HmAllOrderTangentFrameJets

/-! The smoothly varying projection onto the sphere tangent plane. -/

namespace Schauder

open scoped ContDiff InnerProductSpace

noncomputable section

def hmTangentProjectionCLM (θ : hmSphere) : Vec 3 →L[ℝ] Vec 3 :=
  ContinuousLinearMap.id ℝ _ - (innerSL ℝ θ.val).smulRight θ.val

theorem hmTangentProjectionCLM_apply (θ : hmSphere) (v : Vec 3) :
    hmTangentProjectionCLM θ v = hmTangentProjection θ v := by
  change v - ⟪θ.val, v⟫_ℝ • θ.val = v - ⟪v, θ.val⟫_ℝ • θ.val
  rw [real_inner_comm θ.val v]

theorem contDiffAt_hmTangentProjectionCLM (A : LinkAtlas 2 hmSphere)
    {i : Fin A.count} {p : Vec 2} (hp : p ∈ (A.param i).source) (m : ℕ) :
    ContDiffAt ℝ m (fun q => hmTangentProjectionCLM ((A.param i) q)) p := by
  let X (q : Vec 2) := ((A.param i) q).val
  have hX : ContDiffAt ℝ m X p :=
    (A.smooth_param i m).contDiffAt ((A.param i).open_source.mem_nhds hp)
  let L : Vec 3 →L[ℝ] (Vec 3 →L[ℝ] ℝ) := innerSL ℝ
  have hinner : ContDiffAt ℝ m (fun q => innerSL ℝ (X q)) p :=
    L.contDiff.contDiffAt.comp p hX
  exact contDiffAt_const.sub (hinner.smulRight hX)

/-- Every smooth tangent chart jet is fixed by the tangent projector. -/
theorem hmTangentProjectionCLM_hmChartJet (x : Vec 2 → hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) (k : ℕ) (p : Vec 2) (I : Fin k → Fin 2) :
    hmTangentProjectionCLM (x p) (hmChartJet x u k p I) = hmChartJet x u k p I := by
  rw [hmTangentProjectionCLM_apply, hmTangentProjection, hmChartJet_inner_radial x u htan,
    zero_smul, sub_zero]

end

end Schauder
