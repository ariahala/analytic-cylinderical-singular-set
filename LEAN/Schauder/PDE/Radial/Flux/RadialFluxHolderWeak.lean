import Schauder.PDE.Radial.Flux.RadialFluxCartesianWeak
import Schauder.PDE.Radial.Lifting.RadialSliceZeroSpine
import Schauder.PDE.Radial.Flux.RadialFluxPrimitiveHolder
import Schauder.Analysis.Holder.CylinderHolderBound
import Schauder.PDE.Radial.Lifting.RadialLiftSourceIntegrability

namespace Schauder

open MeasureTheory Filter Set
open scoped BigOperators ContDiff Interval ENNReal NNReal Topology

/-- The radial primitive of a Hölder forcing with zero spine trace
provides a weak divergence representation on the product cylinder. -/
theorem radialFlux_weak_divergence_of_cylHolder {k n d : ℕ}
    (hk : 2 ≤ k) {α K : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (g : Point n → Vec d) (hg : cylHolder α 1 g ≤ (K : ℝ≥0∞))
    (hspine : ∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 g y 0)
    (hdecay : ∀ p ∈ cylinder n 1, ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) :
    let E := Vec k × Vec n
    let D : Set E := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let G (p : E) : Vec d := if p.1 = 0 then 0 else g (‖p.1‖, p.2)
    let B (p : E) : Vec d := ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ‖p.1‖, p.2)
    let A (i : Fin k) (p : E) : Vec d := (p.1 i / ‖p.1‖) • B p
    AEStronglyMeasurable G (volume.restrict D) ∧
      (∀ p ∈ D, p.1 ≠ 0 → ‖G p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ)) ∧
      ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
      (∫ p in D, φ p • (‖p.1‖⁻¹ • G p)) =
        -(∫ p in D, ∑ i : Fin k, fderiv ℝ φ p (EuclideanSpace.single i 1, 0) • A i p) := by
  intro E D G B A
  let U : Set E := D \ {p | p.1 = 0}
  let T (p : E) : Point n := (‖p.1‖, p.2)
  let g₀ (p : Point n) := if p.1 = 0 then (0 : Vec d) else g p
  let b₀ (p : Point n) : Vec d :=
    ∫ s in Ioc (0 : ℝ) 1, s ^ (k - 2) • g₀ (s * p.1, p.2)
  let b (p : E) : Vec d :=
    ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g₀ (s * ‖p.1‖, p.2)
  have hTcont : Continuous T := continuous_fst.norm.prodMk continuous_snd
  have hTmem : MapsTo T U (cylinder n 1) := by
    intro p hp
    have hb : ‖p.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hp.1.1
    exact ⟨⟨norm_pos_iff.mpr hp.2, hb⟩, hp.1.2⟩
  have hgfin : cylHolder α 1 g < ⊤ := hg.trans_lt (by simp)
  have hgc := (uniformContinuousOn_of_cylHolder hα hgfin).continuousOn
  have hg₀ (p : Point n) (hp : p ∈ cylinder n 1) : g₀ p = g p :=
    ite_eq_right hp.1.1.ne'
  have hgc₀ : ContinuousOn g₀ (cylinder n 1) := hgc.congr hg₀
  have hsp₀ (y : Vec n) (hy : y ∈ Metric.ball (0 : Vec n) 1) :
      has_spine_value 1 g₀ y 0 := by
    refine (hspine y hy).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := cylinder n 1) (a := (0, y))] with p hp
    exact (hg₀ p hp).symm
  have hinc (p : Point n) (hp : p ∈ cylinder n 1)
      (q : Point n) (hq : q ∈ cylinder n 1) :
      ‖g₀ p - g₀ q‖ ≤ (K : ℝ) * jointDist p q ^ (α : ℝ) := by
    rw [hg₀ p hp, hg₀ q hq]
    apply (norm_sub_le_cylHolder_mul_on hgfin hp hq).trans
    apply mul_le_mul_of_nonneg_right
    · simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono (by simp) hg
    · exact Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _
  obtain ⟨hbs, hbi⟩ := radialFluxPrimitive_joint_bounds k n d hk α hα hα₁
    1 zero_lt_one K g₀ hinc hsp₀
  have hK : (K : ℝ) / ((k : ℝ) - 1) ≤ (K : ℝ) := by
    have h₀ : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h₁ : 1 ≤ (k : ℝ) - 1 := by linarith only [h₀]
    exact (div_le_iff₀ (zero_lt_one.trans_le h₁)).2 (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h₁ K.coe_nonneg)
  have hbs₀ (p : Point n) (hp : p ∈ cylinder n 1) : ‖b₀ p‖ ≤ (K : ℝ) := by
    have hpow : p.1 ^ (α : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hp.1.1.le hp.1.2.le α.coe_nonneg
    refine (hbs p hp).trans ?_
    calc
      _ ≤ (K : ℝ) * p.1 ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hp.1.1.le _)
      _ ≤ (K : ℝ) := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow K.coe_nonneg
  have hbHolder : cylHolder α 1 b₀ ≤ ((K + K : ℝ≥0) : ℝ≥0∞) := by
    apply cylHolder_le_of_pointwise α 1 b₀ K K hbs₀
    intro p hp q hq
    exact (hbi p hp q hq).trans (mul_le_mul_of_nonneg_right hK
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))
  have hbcont : ContinuousOn b U := by
    have hc := (uniformContinuousOn_of_cylHolder hα (hbHolder.trans_lt (by simp))).continuousOn
    have heq : b = b₀ ∘ T := by
      funext p
      exact intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    exact hc.comp hTcont.continuousOn hTmem
  have hbBound : ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ U, ‖b p‖ ≤ M := by
    refine ⟨K, K.coe_nonneg, fun p hp => ?_⟩
    have heq : b p = b₀ (T p) := intervalIntegral.integral_of_le zero_le_one
    rw [heq]
    exact hbs₀ (T p) (hTmem hp)
  have hG : (g₀ ∘ T) = G := by
    funext p
    simp only [g₀, T, G, Function.comp_apply, norm_eq_zero]
  have hGc : ContinuousOn G U := hG ▸ hgc₀.comp hTcont.continuousOn hTmem
  have hDmeas : MeasurableSet D := (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
  have hUmeas : MeasurableSet U :=
    hDmeas.diff (isClosed_eq continuous_fst continuous_const).measurableSet
  have hm : AEStronglyMeasurable G (volume.restrict D) := by
    have hi : AEStronglyMeasurable (U.indicator G) (volume : Measure E) :=
      (aestronglyMeasurable_indicator_iff hUmeas).2 (hGc.aestronglyMeasurable hUmeas)
    refine (hi.mono_ac Measure.restrict_le_self.absolutelyContinuous).congr ?_
    filter_upwards [ae_restrict_mem hDmeas] with p hp
    by_cases hx : p.1 = 0
    · have hpU : p ∉ U := fun hu => hu.2 hx
      simp only [indicator_of_notMem hpU, G, if_pos hx]
    · exact indicator_of_mem (show p ∈ U from ⟨hp, hx⟩) G
  have hGdecay (p : E) (hp : p ∈ D) (hx : p.1 ≠ 0) :
      ‖G p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
    simpa only [G, ite_eq_right hx] using hdecay (T p) (hTmem ⟨hp, hx⟩)
  have hsource : IntegrableOn (fun p : E => ‖p.1‖⁻¹ • G p) D :=
    integrableOn_radialLift_div_radius k n d (by omega) α hα hα₁ 1 zero_lt_one K G hm hGdecay
  have hG₀ (p : E) : g₀ (‖p.1‖, p.2) = G p := congrFun hG p
  have hsource₀ : IntegrableOn (fun p : E => ‖p.1‖⁻¹ • g₀ (‖p.1‖, p.2)) D := by
    simpa only [hG₀] using hsource
  refine ⟨hm, hGdecay, ?_⟩
  intro φ hφ hφc hφD
  have hweak := radialFlux_weak_divergence hk g₀ hbcont
    (hGc.congr fun p _ => hG₀ p) hbBound hsource₀
    (fun y hy R hR => continuousOn_radialSlice_zeroSpine g hgc y hy (hspine y hy) R hR.2)
    φ hφ hφc hφD
  have hfield (i : Fin k) (p : E) :
      (p.1 i / ‖p.1‖) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g₀ (s * ‖p.1‖, p.2)) =
        A i p := by
    change (p.1 i / ‖p.1‖) • b p = A i p
    by_cases hx : p.1 = 0
    · simp only [hx, norm_zero, div_zero, A, zero_smul]
    · exact congrArg (fun w : Vec d => (p.1 i / ‖p.1‖) • w)
        (radialFlux_primitive_eq_zeroSpine g k p.2 (norm_pos_iff.mpr hx))
  simpa only [hfield, hG₀] using hweak

end Schauder
