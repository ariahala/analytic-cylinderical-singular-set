import Schauder.PDE.Radial.Flux.RadialFluxOffAxisAssembly
import Schauder.PDE.Radial.Flux.RadialFluxHyperplaneRemoval
import Schauder.PDE.Radial.Coordinates.RadialProductInverseNorm

namespace Schauder

open Set MeasureTheory Filter
open scoped BigOperators ContDiff Interval

/-- The primitive flux has weak divergence equal to the radial forcing divided
by radius, including tests whose support meets the spine. -/
theorem radialFlux_weak_divergence {k n d : ℕ}
    (hk : 2 ≤ k) (g : Point n → Vec d) :
    let E := Vec k × Vec n
    let D : Set E := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
    let U : Set E := D \ {p | p.1 = 0}
    let b (p : E) : Vec d :=
      ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ‖p.1‖, p.2)
    let G (p : E) : Vec d := g (‖p.1‖, p.2)
    let q (p : E) : Vec d := ‖p.1‖⁻¹ • G p
    let A (i : Fin k) (p : E) : Vec d := (p.1 i / ‖p.1‖) • b p
    ContinuousOn b U → ContinuousOn G U →
    (∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ U, ‖b p‖ ≤ M) →
    IntegrableOn q D →
    (∀ y ∈ Metric.ball (0 : Vec n) 1, ∀ R ∈ Ioo (0 : ℝ) 1,
      ContinuousOn (fun t : ℝ => g (t, y)) (Icc 0 R)) →
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ p in D, φ p • q p) =
        -(∫ p in D, ∑ i : Fin k, fderiv ℝ φ p (EuclideanSpace.single i 1, 0) • A i p) := by
  intro E D U b G q A hb hG hbound hq hsl φ hφ hφc hφD
  let μ : Measure E := volume.restrict D
  let b₀ := U.indicator b
  let j : Fin k := ⟨0, by omega⟩
  let v (i : Fin k) : E := (EuclideanSpace.single i 1, 0)
  have hD : MeasurableSet D := (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
  have hU : MeasurableSet U := hD.diff (isClosed_eq continuous_fst continuous_const).measurableSet
  have hb₀ : AEStronglyMeasurable b₀ μ := by
    have hi := hb.aestronglyMeasurable hU (μ := (volume : Measure E))
    exact (aestronglyMeasurable_indicator_iff hU).2 hi |>.mono_ac Measure.restrict_le_self.absolutelyContinuous
  obtain ⟨M, hM₀, hM⟩ := hbound
  have hMe : ∃ M : ℝ, ∀ᵐ p ∂μ, ‖b₀ p‖ ≤ M := by
    refine ⟨M, Eventually.of_forall fun p => ?_⟩
    by_cases hp : p ∈ U
    · rw [show b₀ p = b p from indicator_of_mem hp _]
      exact hM p hp
    · simp only [b₀, indicator_of_notMem hp, norm_zero]
      exact hM₀
  have hinv : Integrable (fun p : E => ‖p.1‖⁻¹) μ :=
    integrableOn_inv_norm_radial_product_unit k n hk
  have hA (i : Fin k) {p : E} (hp : p ∈ D) :
      (p.1 i / ‖p.1‖) • b₀ p = A i p := by
    by_cases hz : p.1 = 0
    · simp only [A, hz, norm_zero, div_zero, zero_smul]
    · exact congrArg (fun c : Vec d => (p.1 i / ‖p.1‖) • c)
        (indicator_of_mem (show p ∈ U from ⟨hp, hz⟩) b)
  have hfield (ψ : E → ℝ) :
      (∫ p in D, ∑ i : Fin k, fderiv ℝ ψ p (v i) • ((p.1 i / ‖p.1‖) • b₀ p)) =
        ∫ p in D, ∑ i : Fin k, fderiv ℝ ψ p (v i) • A i p := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hD] with p hp
    exact Finset.sum_congr rfl fun i _ =>
      congrArg (fun c : Vec d => fderiv ℝ ψ p (v i) • c) (hA i hp)
  have hweak (ψ : E → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
      (hψD : tsupport ψ ⊆ D \ {p | p.1 j = 0}) :
      (∫ p in D, ψ p • q p) =
        -(∫ p in D, ∑ i : Fin k, fderiv ℝ ψ p (v i) • ((p.1 i / ‖p.1‖) • b₀ p)) := by
    rw [hfield]
    exact radialFlux_weak_divergence_offAxis hk g hb hG hsl ψ hψ hψc
      (fun p hp => ⟨(hψD hp).1, fun hz => (hψD hp).2 (by
        change p.1 = 0 at hz
        change p.1 j = 0
        simp [hz])⟩)
  have hout := radialFlux_weak_extend_across_hyperplane k n d hk j b₀ q
    hb₀ hMe hq hinv hweak φ hφ hφc hφD
  change (∫ p in D, φ p • q p) =
    -(∫ p in D, ∑ i : Fin k, fderiv ℝ φ p (v i) • ((p.1 i / ‖p.1‖) • b₀ p)) at hout
  rw [hfield] at hout
  exact hout

end Schauder
