import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonStationaryVagueConvergence
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySpatialTestPowerRate

/-! # Vague convergence of the spatial marginal at Simon centers -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D N : ℕ}

/-- The projection coordinate of the varifold of a closed set has norm at most one. -/
theorem ae_surfaceVarifold_plane_mem_closedBall {S : Set (Vec D)} (hS : IsClosed S) :
    ∀ᵐ q ∂surfaceVarifold N S, q.2 ∈ closedBall (0 : PlaneMatrix D) 1 := by
  have hMeas : MeasurableSet {q : Vec D × PlaneMatrix D | q.2 ∈ closedBall 0 1} :=
    measurable_snd measurableSet_closedBall
  rw [surfaceVarifold]
  apply (ae_map_iff (aemeasurable_position_tangentProjection_restrict_regularSet N hS) hMeas).2
  apply Eventually.of_forall
  intro x
  change tangentProjection S x ∈ closedBall (0 : PlaneMatrix D) 1
  rw [mem_closedBall, dist_zero_right, tangentProjection]
  let P := Submodule.span ℝ (tangentConeAt ℝ S x)
  exact P.starProjection.opNorm_le_bound zero_le_one fun v =>
    by simpa only [one_mul] using P.norm_starProjection_apply_le v

private theorem ae_stationaryBlowup_plane_mem_closedBall {M : VarifoldMeasure D}
    (hM : IsMultiplicityOneStationary N M) (p : Vec D) (r : ℝ) :
    ∀ᵐ q ∂blowup N M p r, q.2 ∈ closedBall (0 : PlaneMatrix D) 1 := by
  let F (z : Vec D × PlaneMatrix D) := (r⁻¹ • (z.1 - p), z.2)
  have hF : Measurable F := by fun_prop
  have hMProj : ∀ᵐ q ∂M, q.2 ∈ closedBall (0 : PlaneMatrix D) 1 := by
    rw [hM.2.1]
    exact ae_surfaceVarifold_plane_mem_closedBall (weight M).isClosed_support
  have hMap := (ae_map_iff hF.aemeasurable (measurable_snd measurableSet_closedBall :
    MeasurableSet {q : Vec D × PlaneMatrix D | q.2 ∈ closedBall 0 1})).2 hMProj
  exact Measure.ae_smul_measure hMap _

/-- Vague convergence of lifted measures implies vague convergence of their
spatial marginals when the projection coordinate stays in the common unit ball. -/
theorem tendsto_integral_weight_of_vague_of_plane_mem_closedBall
    {I : Type*} {L : Filter I} {V : I → VarifoldMeasure D} {W : VarifoldMeasure D}
    (hV : ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ q, f q ∂V i) L (𝓝 (∫ q, f q ∂W)))
    (hPlanes : ∀ᶠ i in L, ∀ᵐ q ∂V i, q.2 ∈ closedBall (0 : PlaneMatrix D) 1)
    (hPlaneW : ∀ᵐ q ∂W, q.2 ∈ closedBall (0 : PlaneMatrix D) 1)
    {f : Vec D → ℝ} (hf : Continuous f) (hCompact : HasCompactSupport f) :
    Tendsto (fun i => ∫ x, f x ∂weight (V i)) L (𝓝 (∫ x, f x ∂weight W)) := by
  obtain ⟨χ,hχ,_,hχCompact,_⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_closedBall (0 : PlaneMatrix D) 1) isClosed_empty (disjoint_empty _)
  let F (z : Vec D × PlaneMatrix D) := f z.1 * χ z.2
  have hF : Continuous F := (hf.comp continuous_fst).mul (χ.continuous.comp continuous_snd)
  have hComp : HasCompactSupport F := by
    apply HasCompactSupport.of_support_subset_isCompact (hCompact.prod hχCompact)
    intro z hz
    have hz' : f z.1 * χ z.2 ≠ 0 := hz
    exact ⟨subset_tsupport f (Function.mem_support.mpr (left_ne_zero_of_mul hz')),
      subset_tsupport (⇑χ) (Function.mem_support.mpr (right_ne_zero_of_mul hz'))⟩
  have hInt (μ : VarifoldMeasure D) (h : ∀ᵐ q ∂μ, q.2 ∈ closedBall (0 : PlaneMatrix D) 1) :
      (∫ q, F q ∂μ) = ∫ x, f x ∂weight μ := by
    rw [weight, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [h] with q hq
    have hχq : χ q.2 = 1 := hχ hq
    simp only [F, hχq, mul_one]
  have ht := hV F hF hComp
  rw [hInt W hPlaneW] at ht
  refine ht.congr' ?_
  filter_upwards [hPlanes] with i hi
  exact hInt (V i) hi

/-- At each Simon spine point the spatial weight converges through all positive
scales when tested against a continuous compactly supported spatial function. -/
theorem SimonData.tendsto_integral_weight_blowup_cylinderAt
    {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {chart : NormalizedLinkChart A k}
    {M : VarifoldMeasure (d + n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
    {σ τ S ε : ℝ} {bounds : ℕ → ℝ → ℝ}
    (hSimon : SimonData chart M Φ b σ τ S ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {y : Vec n} (hy : y ∈ ball 0 (2 * τ))
    {f : Vec (d + n) → ℝ} (hf : Continuous f) (hCompact : HasCompactSupport f) :
    let p := (splitCoords d n).symm (Φ y, y)
    let W := surfaceVarifold (k + n) (cylinderAt chart Φ b y)
    Tendsto (fun ρ => ∫ x, f x ∂weight (blowup (k + n) M p ρ)) (𝓝[>] 0)
      (𝓝 (∫ x, f x ∂weight W)) := by
  intro p W
  exact tendsto_integral_weight_of_vague_of_plane_mem_closedBall
    (hSimon.tendsto_integral_blowup_cylinderAt hM hy)
    (Eventually.of_forall fun ρ => ae_stationaryBlowup_plane_mem_closedBall hM p ρ)
    (ae_surfaceVarifold_plane_mem_closedBall (isClosed_cylinderAt_of_sphere hs y)) hf hCompact

/-- A bound on the perpendicular test integral with uniform constants on the
spine gives a uniform power rate for the spatial tests of the selected tangent. -/
theorem SimonData.abs_integral_weight_blowup_sub_le_of_uniform_radial_bound
    {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {chart : NormalizedLinkChart A k}
    {M : VarifoldMeasure (d + n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
    {σ τ S ε : ℝ} {bounds : ℕ → ℝ → ℝ}
    (hSimon : SimonData chart M Φ b σ τ S ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) {f : Vec (d + n) → ℝ}
    (hf : ContDiff ℝ 1 f) (hCompact : HasCompactSupport f) {C α R : ℝ} (hα : 0 < α)
    (hBound : ∀ y ∈ ball 0 (2 * τ), ∀ ρ ∈ Ioo (0 : ℝ) R,
      let p := (splitCoords d n).symm (Φ y, y)
      |∫ x, fderiv ℝ f (ρ⁻¹ • (x-p))
        (ρ⁻¹ • (x-p) - tangentProjection (weight M).support x (ρ⁻¹ • (x-p))) ∂(weight M)| ≤
        C * ρ ^ (((k + n : ℕ) : ℝ) + α)) :
    ∀ y ∈ ball 0 (2 * τ), ∀ ρ ∈ Ioo (0 : ℝ) R,
      let p := (splitCoords d n).symm (Φ y, y)
      let W := surfaceVarifold (k + n) (cylinderAt chart Φ b y)
      |(∫ x, f x ∂weight (blowup (k + n) M p ρ)) - ∫ x, f x ∂weight W| ≤ (C / α) * ρ ^ α := by
  intro y hy ρ hρ
  exact hM.abs_spatialTest_blowup_sub_le_of_integral_radial_bound _ hf hCompact hα
    (hSimon.tendsto_integral_weight_blowup_cylinderAt hM hs hy hf.continuous hCompact) (hBound y hy) hρ

end Schauder.Analyticity
