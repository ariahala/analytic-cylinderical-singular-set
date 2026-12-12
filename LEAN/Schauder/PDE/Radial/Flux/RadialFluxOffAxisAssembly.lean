import Schauder.Analysis.Calculus.LineIBPFinsetOnSupport
import Schauder.PDE.Radial.Flux.RadialFluxLineDerivative

namespace Schauder

open Set MeasureTheory
open scoped BigOperators ContDiff Interval NNReal

/-- For tests supported away from the spine, sum the weak identities
for the coordinate derivatives of the radial flux. -/
theorem radialFlux_weak_divergence_offAxis {k n d : ℕ}
    (hk : 2 ≤ k) (g : Point n → Vec d) :
    let E := Vec k × Vec n
    let D : Set E := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
    let U : Set E := D \ {p | p.1 = 0}
    let b (p : E) : Vec d :=
      ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ‖p.1‖, p.2)
    let G (p : E) : Vec d := g (‖p.1‖, p.2)
    let A (i : Fin k) (p : E) : Vec d := (p.1 i / ‖p.1‖) • b p
    ContinuousOn b U → ContinuousOn G U →
    (∀ y ∈ Metric.ball (0 : Vec n) 1, ∀ R ∈ Ioo (0 : ℝ) 1,
      ContinuousOn (fun t : ℝ => g (t, y)) (Icc 0 R)) →
    ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ p in D, φ p • (‖p.1‖⁻¹ • G p)) =
        -(∫ p in D, ∑ i : Fin k, fderiv ℝ φ p (EuclideanSpace.single i 1, 0) • A i p) := by
  intro E D U b G A hb hG hg φ hφ hφc hφU
  letI : (volume : Measure E).IsAddHaarMeasure := by
    change ((volume : Measure (Vec k)).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  let r (p : E) : ℝ := ‖p.1‖
  let c (i : Fin k) (p : E) : ℝ := p.1 i
  let v (i : Fin k) : E := (EuclideanSpace.single i 1, 0)
  let J (i : Fin k) (p : E) : Vec d :=
    (r p)⁻¹ • b p + ((c i p) ^ 2 / (r p) ^ 3) • (G p - (k : ℝ) • b p)
  have hr : ContinuousOn r U := continuous_fst.norm.continuousOn
  have hne (p : E) (hp : p ∈ U) : r p ≠ 0 := (norm_pos_iff.mpr hp.2).ne'
  have hc (i : Fin k) : ContinuousOn (c i) U :=
    ((EuclideanSpace.proj i).continuous.comp continuous_fst).continuousOn
  have hA (i : Fin k) : ContinuousOn (A i) U :=
    ((hc i).div hr hne).smul hb
  have hJ (i : Fin k) : ContinuousOn (J i) U :=
    continuousOn_radialFlux_coordinate_derivative hb hG (fun _ hp => hp.2) i
  have hline (i : Fin k) (p : E) (hp : p ∈ U) : HasLineDerivAt ℝ (A i) (J i p) p (v i) := by
    have hpB : ‖p.1‖ < 1 := by
      simpa only [Metric.mem_ball, dist_zero_right] using hp.1.1
    have hpos : 0 < ‖p.1‖ := norm_pos_iff.mpr hp.2
    let R := (‖p.1‖ + 1) / 2
    have hR : R ∈ Ioo (0 : ℝ) 1 :=
      ⟨by dsimp [R]; linarith only [hpos], by dsimp [R]; linarith only [hpB]⟩
    have hsmall : ‖p.1‖ < R := by dsimp [R]; linarith only [hpB]
    exact hasLineDerivAt_radialFlux_coordinate hk g p.1 p.2 i R
      hpos hsmall (hg p.2 hp.1.2 R hR)
  have hsum (p : E) (hp : p ∈ U) : (∑ i, J i p) = (r p)⁻¹ • G p :=
    sum_radialFlux_coordinate_derivatives p.1 hp.2 (b p) (G p)
  exact integral_smul_sum_lineDeriv_eq_neg_sum_of_tsupport_subset
    (μ := (volume : Measure E)) (sdiff_subset : U ⊆ D) v A J
    (fun p => (r p)⁻¹ • G p) hA hJ hline hsum (hφ.of_le (by simp)) hφc hφU

end Schauder
