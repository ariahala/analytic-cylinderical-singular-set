import Schauder.Geometry.Sphere.Jacobi.HmAngularChartEllipticEstimate
import Schauder.Geometry.Sphere.Sobolev.HmChartCutoffSobolevUpper

/-! Nested cutoffs for the shifted tangent angular equation. -/

namespace Schauder

open Filter Metric Set TauCeti TopologicalSpace
open scoped SchwartzMap Topology BesselPotentialSpace

/-- The inner cutoff of the solution and the middle cutoff of its angular
image satisfy the Euclidean interior estimate in a sphere chart. -/
theorem LinkAtlas.exists_hmShiftedAngular_chart_cutoff_estimate (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (shift : ℝ) {x : Vec 2} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsource : closedBall x R ⊆ (A.param i).source)
    (φ ψ χ : 𝓢(Vec 2, ℂ)) (hφ : HasCompactSupport φ) (hψ : tsupport ψ ⊆ closedBall x r)
    (hnear : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ y ∈ closedBall x r)
    (hχ : HasCompactSupport χ) (hχsource : tsupport χ ⊆ (A.param i).source)
    (hχone : ∀ᶠ y in 𝓝ˢ (tsupport ψ), χ y = 1)
    (s : ℝ) (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothHmTangentSection A), ∃ v w z : 𝓢(Vec 2, ComplexVec 3),
      (∀ y, v y = χ y • euclideanOfReal (u.val (A.param i y))) ∧
      (∀ y, z y = φ y • euclideanOfReal (u.val (A.param i y))) ∧
      (∀ y ∈ (A.param i).source, w y = ψ y • euclideanOfReal
        (shift • u.val (A.param i y) - (∑ I : Fin 2 → Fin 2,
          (linkChartMetric (A.param i) y)⁻¹ (I 0) (I 1) • hmChartJet (A.param i) u.val 2 y I))) ∧
      (∀ y ∉ tsupport ψ, w y = 0) ∧
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 z‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM (s - (2 : ℝ)) 2 w‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 v‖) := by
  obtain ⟨C, hC0, hC⟩ := A.exists_hmShiftedAngular_chart_interior_estimate i shift hr hrR hsource
    φ ψ hφ hψ hnear s hs
  refine ⟨C, hC0, fun u => ?_⟩
  obtain ⟨v, hv⟩ := A.exists_schwartz_tangentSection_chart_cutoff i u χ hχ hχsource
  have hEq (y : Vec 2) (hy : y ∈ tsupport ψ) :
      (⇑v : Vec 2 → ComplexVec 3) =ᶠ[𝓝 y] fun q => euclideanOfReal (u.val (A.param i q)) := by
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hy)] with q hq
    rw [hv q, hq, one_smul]
  obtain ⟨w, hw, hw0, hbound⟩ := hC u.val u.property.1 u.property.2 v hEq
  let z := SchwartzMap.smulLeftCLM (ComplexVec 3) (φ : Vec 2 → ℂ) v
  have hz : BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 v) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 z :=
    BesselPotentialSpace.ext (by simp [z, TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq])
  rw [hz] at hbound
  refine ⟨v, w, z, hv, fun y => ?_, hw, hw0, hbound⟩
  rw [show z y = φ y • v y from SchwartzMap.smulLeftCLM_apply_apply
    φ.hasTemperateGrowth v y, hv y]
  by_cases hy : y ∈ tsupport φ
  · have hψy := (hnear.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
    have hψsupp : y ∈ tsupport ψ := subset_tsupport ψ (by
      change ψ y ≠ 0
      rw [hψy.1]
      exact one_ne_zero)
    rw [(hχone.filter_mono (nhds_le_nhdsSet hψsupp)).self_of_nhds, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]

end Schauder
