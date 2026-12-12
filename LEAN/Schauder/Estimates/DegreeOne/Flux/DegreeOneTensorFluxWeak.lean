import Schauder.Estimates.DegreeOne.Reduction.DegreeOneRadialPrimitiveHolder
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneAngularDerivative
import Schauder.PDE.Radial.Flux.RadialFluxHolderWeak
import Schauder.PDE.Radial.Flux.RadialFluxHyperplaneRemoval
import Schauder.PDE.Radial.Coordinates.RadialProductInverseNorm
import Schauder.PDE.Radial.Lifting.RadialLiftSourceIntegrability

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal Topology RealInnerProductSpace

theorem degree_one_tensor_flux_weak_divergence :
∀ {k n d : ℕ} (hk : 2 ≤ k) {α K : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (f : Point n → Vec d), cylHolder α 1 f ≤ (K : ℝ≥0∞) →
    (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y 0) →
    (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
    ∀ (i : Fin k),
    let E := Vec k × Vec n
    let D : Set E := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let b (p : E) : Vec d := if p.1 = 0 then 0 else
      ∫ s in (0 : ℝ)..1, s ^ (k - 2) • f (s * ‖p.1‖, p.2)
    let T (j : Fin k) (p : E) : Vec d := (p.1 j / ‖p.1‖) • ((p.1 i / ‖p.1‖) • b p)
    let q (p : E) : Vec d := (p.1 i / ‖p.1‖ ^ 2) • f (‖p.1‖, p.2)
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ p in D, φ p • q p) =
        -(∫ p in D, ∑ j : Fin k, fderiv ℝ φ p (EuclideanSpace.single j 1, 0) • T j p) := by
  intro k n d hk α K hα hα₁ f hf hspine hdecay i E D b T q
  letI : ContinuousSMul ℝ E := Prod.continuousSMul
  let μ : Measure E := volume.restrict D
  let θ (j : Fin k) (p : E) : ℝ := p.1 j / ‖p.1‖
  let v (j : Fin k) : E := (EuclideanSpace.single j 1, 0)
  let G (p : E) : Vec d := if p.1 = 0 then 0 else f (‖p.1‖, p.2)
  let B (p : E) : Vec d :=
    ∫ s in (0 : ℝ)..1, s ^ (k - 2) • f (s * ‖p.1‖, p.2)
  let S (p : E) : Vec d := ‖p.1‖⁻¹ • G p
  let b' (p : E) : Vec d := θ i p • b p

  obtain ⟨hG, hGdecay, hweak⟩ :=
    radialFlux_weak_divergence_of_cylHolder (k := k) hk hα hα₁ f hf hspine hdecay
  obtain ⟨hbHolder, hbSize⟩ :=
    degree_one_radial_primitive_holder (k := k) hk hα hα₁ f hf hspine
  have hD : MeasurableSet D :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
  have hbCont : ContinuousOn b D := hbHolder.continuousOn hα
  have hθMeas : AEStronglyMeasurable (θ i) μ := by
    have hcoord : Continuous (fun p : E => p.1 i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_fst
    exact (hcoord.measurable.div continuous_fst.norm.measurable).aestronglyMeasurable
  have hθBound (p : E) : ‖θ i p‖ ≤ 1 := by
    by_cases hz : p.1 = 0
    · simp [θ, hz]
    have hr : 0 < ‖p.1‖ := norm_pos_iff.mpr hz
    have hc : ‖p.1 i‖ ≤ ‖p.1‖ := by
      first
      | exact PiLp.norm_apply_le p.1 i
      | exact PiLp.norm_apply_le (by norm_num) p.1 i
      | rw [EuclideanSpace.norm_eq]
        apply (Real.le_sqrt (norm_nonneg _) (by positivity)).2
        exact Finset.single_le_sum (fun j _ => sq_nonneg ‖p.1 j‖) (Finset.mem_univ i)
    change ‖p.1 i / ‖p.1‖‖ ≤ 1
    rw [norm_div, Real.norm_of_nonneg hr.le]
    exact (div_le_iff₀ hr).2 (by simpa only [one_mul] using hc)
  have hb'Meas : AEStronglyMeasurable b' μ :=
    hθMeas.smul (hbCont.aestronglyMeasurable hD)
  have hb'Bound : ∃ M : ℝ, ∀ᵐ p ∂μ, ‖b' p‖ ≤ M := by
    refine ⟨K, ?_⟩
    filter_upwards [ae_restrict_mem hD] with p hp
    have hr : ‖p.1‖ ≤ 1 := by
      have hp₁ : p.1 ∈ Metric.ball (0 : Vec k) 1 := hp.1
      have hrlt : ‖p.1‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right] using hp₁
      exact hrlt.le
    have hpow : ‖p.1‖ ^ (α : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow (norm_nonneg _) hr α.coe_nonneg
    calc
      ‖b' p‖ = ‖θ i p‖ * ‖b p‖ := norm_smul _ _
      _ ≤ 1 * ‖b p‖ := mul_le_mul_of_nonneg_right (hθBound p) (norm_nonneg _)
      _ ≤ (K : ℝ) := by
        rw [one_mul]
        exact (hbSize p hp).trans (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow K.coe_nonneg)

  have hS : Integrable S μ :=
    integrableOn_radialLift_div_radius k n d (by omega) α hα hα₁
      1 zero_lt_one K G hG hGdecay
  have hqEq (p : E) : θ i p • S p = q p := by
    by_cases hz : p.1 = 0
    · simp [θ, S, G, q, hz]
    have hr : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hz
    simp only [S, smul_smul, G, if_neg hz, θ, q]
    congr 1
    field_simp [hr] <;> ring
  have hq : Integrable q μ := by
    have hbound : ∀ᵐ p ∂μ, ‖θ i p‖ ≤ (1 : ℝ) :=
      Filter.Eventually.of_forall hθBound
    have hi : Integrable (fun p => θ i p • S p) μ := by
      first
      | exact hS.bdd_smul hθMeas hbound
      | exact hS.bdd_smul hθMeas 1 hbound
      | exact hS.bdd_smul 1 hθMeas hbound
      | refine hS.norm.mono' (hθMeas.smul hS.aestronglyMeasurable) ?_
        filter_upwards [hbound] with p hp
        rw [norm_smul]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp (norm_nonneg (S p))
    exact hi.congr (Filter.Eventually.of_forall hqEq)

  have htest (φ : E → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
      (hφD : tsupport φ ⊆ D \ {p : E | p.1 i = 0}) :
      (∫ p in D, φ p • q p) =
        -(∫ p in D, ∑ j : Fin k, fderiv ℝ φ p (v j) • T j p) := by
    let ψ (p : E) : ℝ := φ p * θ i p
    have hψsupp : tsupport ψ ⊆ tsupport φ := by
      apply closure_mono
      intro p hp
      change ψ p ≠ 0 at hp
      change φ p ≠ 0
      intro hzero
      exact hp (by simp only [ψ, hzero, zero_mul])
    have hψc : HasCompactSupport ψ :=
      hφc.of_isClosed_subset isClosed_closure hψsupp
    have hψD : tsupport ψ ⊆ D := fun _ hp => (hφD (hψsupp hp)).1
    have hangular (p : E) (hp : p.1 ≠ 0) :
        ContDiffAt ℝ ∞ (θ i) p ∧
          (∑ j : Fin k, θ j p * fderiv ℝ (θ i) p (v j)) = 0 :=
      degree_one_normalized_coordinate_radial_deriv i p hp
    have hψ : ContDiff ℝ ∞ ψ := by
      rw [contDiff_iff_contDiffAt]
      intro p
      by_cases hp : p.1 = 0
      · have hout : p ∉ tsupport φ := fun hmem =>
          (hφD hmem).2 (by simp [hp])
        have hn : (tsupport φ)ᶜ ∈ 𝓝 p :=
          isClosed_closure.isOpen_compl.mem_nhds hout
        have he : ψ =ᶠ[𝓝 p] (fun _ : E => (0 : ℝ)) := by
          filter_upwards [hn] with x hx
          have hx0 : φ x = 0 := by
            by_contra hne
            exact hx (subset_closure hne)
          simp only [ψ, hx0, zero_mul]
        have hzero : ContDiffAt ℝ ∞ (fun _ : E => (0 : ℝ)) p :=
          contDiff_const.contDiffAt
        first
        | exact hzero.congr_of_eventuallyEq he
        | exact hzero.congr_of_eventuallyEq he.symm
      · exact hφ.contDiffAt.mul (hangular p hp).1

    have hψderiv (p : E) (hp : p.1 ≠ 0) (j : Fin k) :
        fderiv ℝ ψ p (v j) =
          φ p * fderiv ℝ (θ i) p (v j) + θ i p * fderiv ℝ φ p (v j) := by
      have hf' := (hφ.differentiable (by simp) p).hasFDerivAt
      have hθ' := ((hangular p hp).1.differentiableAt (by simp)).hasFDerivAt
      change fderiv ℝ (φ * θ i) p (v j) = _
      rw [(hf'.mul hθ').fderiv]
      simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]

    have hleft (p : E) : ψ p • S p = φ p • q p := by
      change (φ p * θ i p) • S p = _
      rw [mul_smul, hqEq]
    have hright (p : E) :
        (∑ j : Fin k, fderiv ℝ ψ p (v j) • (θ j p • B p)) =
          ∑ j : Fin k, fderiv ℝ φ p (v j) • T j p := by
      by_cases hp : p.1 = 0
      · simp [θ, T, hp]
      have hbEq : b p = B p := if_neg hp
      have hterm (j : Fin k) :
          fderiv ℝ ψ p (v j) • (θ j p • B p) =
            (θ j p * fderiv ℝ (θ i) p (v j)) • (φ p • B p) +
              fderiv ℝ φ p (v j) • T j p := by
        change _ =
          (θ j p * fderiv ℝ (θ i) p (v j)) • (φ p • B p) +
            fderiv ℝ φ p (v j) • (θ j p • (θ i p • b p))
        rw [hψderiv p hp j, add_smul, hbEq]
        simp only [smul_smul]
        congr 1 <;> congr 1 <;> ring
      simp only [hterm, Finset.sum_add_distrib]
      rw [← Finset.sum_smul, (hangular p hp).2, zero_smul, zero_add]

    have h := hweak ψ hψ hψc hψD
    change (∫ p in D, ψ p • S p) =
      -(∫ p in D, ∑ j : Fin k, fderiv ℝ ψ p (v j) • (θ j p • B p)) at h
    simpa only [hleft, hright] using h

  exact radialFlux_weak_extend_across_hyperplane k n d hk i b' q
    hb'Meas hb'Bound hq (integrableOn_inv_norm_radial_product_unit k n hk) htest

end Schauder
