import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.ContinuousMap.Compact

/-! # Differentiation of angle-dependent fields in the uniform norm -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

variable {E F K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]

/-- Assemble a continuous family of linear maps on a compact angular space
into a bounded linear map with values in the uniform norm. -/
noncomputable def continuousMapPointwiseLinear (D : C(K, E →L[ℝ] F)) :
    E →L[ℝ] C(K, F) := by
  let L : E →ₗ[ℝ] C(K, F) :=
    { toFun := fun v => ⟨fun θ => D θ v,
        (ContinuousLinearMap.apply ℝ F v).continuous.comp D.continuous⟩
      map_add' := fun u v => by
        ext θ
        exact map_add (D θ) u v
      map_smul' := fun a v => by
        ext θ
        exact map_smul (D θ) a v }
  refine L.mkContinuous ‖D‖ (fun v => (ContinuousMap.norm_le _ (by positivity)).2 ?_)
  intro θ
  exact ((D θ).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (D.norm_coe_le_norm θ) (norm_nonneg v))

@[simp]
theorem continuousMapPointwiseLinear_apply
    (D : C(K, E →L[ℝ] F)) (v : E) (θ : K) :
    continuousMapPointwiseLinear D v θ = D θ v :=
  rfl

/-- A pointwise derivative with joint continuity in the trial parameters
and the angular variable is a derivative in the uniform norm. -/
theorem hasFDerivAt_continuousMap_of_pointwise
    {s : Set E} (hs : IsOpen s) {x : E} (hx : x ∈ s)
    (f : E → C(K, F)) (D : E → C(K, E →L[ℝ] F))
    (hD : ContinuousOn (fun p : E × K => D p.1 p.2) (s ×ˢ univ))
    (hf : ∀ y ∈ s, ∀ θ, HasFDerivAt (fun z => f z θ) (D y θ) y) :
    HasFDerivAt f (continuousMapPointwiseLinear (D x)) x := by
  have hD' : ContinuousAt D x :=
    (ContinuousMap.continuousOn_of_continuousOn_uncurry D hD x hx).continuousAt
      (hs.mem_nhds hx)
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hUniform : TendstoUniformly (fun y θ => D y θ) (D x) (𝓝 x) :=
    ContinuousMap.tendsto_iff_tendstoUniformly.mp hD'
  have hsNear : ∀ᶠ y in 𝓝 x, y ∈ s := hs.mem_nhds hx
  have hnear : {y | y ∈ s ∧ ∀ θ, dist (D x θ) (D y θ) < ε} ∈ 𝓝 x :=
    hsNear.and (Metric.tendstoUniformly_iff.mp hUniform ε hε)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  filter_upwards [ball_mem_nhds x hr] with y hy
  refine (ContinuousMap.norm_le _ (mul_nonneg hε.le (norm_nonneg (y - x)))).2 ?_
  intro θ
  let g (z : E) := f z θ - D x θ (z - x)
  have hg (z : E) (hz : z ∈ ball x r) :
      HasFDerivWithinAt g (D z θ - D x θ) (ball x r) z := by
    have hzlin : HasFDerivAt (fun w : E => D x θ (w - x)) (D x θ) z := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def] using
        (D x θ).hasFDerivAt.comp z (hasFDerivAt_sub_const (𝕜 := ℝ) x)
    exact ((hf z (hball hz).1 θ).sub hzlin).hasFDerivWithinAt
  have hbound (z : E) (hz : z ∈ ball x r) : ‖D z θ - D x θ‖ ≤ ε := by
    have h := (hball hz).2 θ
    rw [dist_comm, dist_eq_norm] at h
    exact h.le
  have hmean := (convex_ball x r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg hbound (mem_ball_self hr) hy
  change ‖f y θ - f x θ - D x θ (y - x)‖ ≤ ε * ‖y - x‖
  simpa only [g, sub_self, map_zero, sub_zero, sub_right_comm] using hmean

end Schauder.Analyticity
