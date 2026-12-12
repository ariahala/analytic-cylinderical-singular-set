import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! # A Taylor estimate for an equation affine in its highest derivative -/

namespace Schauder.Analyticity

open Filter Metric
open scoped Topology

variable {S E W Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Near zero in the lower variables, the error in freezing the highest-order
coefficient is small relative to the size of both jets. The estimate holds
for every highest-order jet, independently of its norm. -/
theorem eventually_affine_highJet_remainder
    {U : E → Y} {U' : E →L[ℝ] Y} (hU : HasFDerivAt U U' 0)
    {B : E → W →L[ℝ] Y} (hB : ContinuousAt B 0) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ z in 𝓝 (0 : E), ∀ w : W,
      ‖(U z + B z w) - U 0 - (U' z + B 0 w)‖ ≤ c * (‖z‖ + ‖w‖) := by
  have hU' : ∀ᶠ z in 𝓝 (0 : E), ‖U z - U 0 - U' z‖ ≤ c * ‖z‖ := by
    simpa only [sub_zero] using hU.isLittleO.bound hc
  have hB' : ∀ᶠ z in 𝓝 (0 : E), dist (B z) (B 0) < c :=
    (Metric.tendsto_nhds.mp hB.tendsto) c hc
  filter_upwards [hU', hB'] with z hu hb
  intro w
  rw [dist_eq_norm] at hb
  calc
    _ = ‖(U z - U 0 - U' z) + (B z - B 0) w‖ := by
      congr 1
      rw [sub_apply]
      abel
    _ ≤ ‖U z - U 0 - U' z‖ + ‖(B z - B 0) w‖ := norm_add_le _ _
    _ ≤ c * ‖z‖ + c * ‖w‖ := add_le_add hu
      (((B z - B 0).le_opNorm w).trans (mul_le_mul_of_nonneg_right hb.le (norm_nonneg _)))
    _ = _ := (mul_add _ _ _).symm

/-- If the full equation takes its value at zero, its linearization is small
in the full height norm as soon as the lower jet lies in a fixed ball.
Differentiation uses only the equation's germ at zero. -/
theorem exists_lowJet_radius_linearization_le
    (Z : S →L[ℝ] E) (H : S →L[ℝ] W) {U : E → Y} {B : E → W →L[ℝ] Y}
    (hU : DifferentiableAt ℝ U 0) (hB : DifferentiableAt ℝ B 0)
    {F : S → Y} {D : S →L[ℝ] Y} (hD : HasFDerivAt F D 0)
    (hF : F =ᶠ[𝓝 0] fun s => U (Z s) + B (Z s) (H s))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : S, ‖Z s‖ < δ → U (Z s) + B (Z s) (H s) = U 0 →
      ‖D s‖ ≤ ε * ‖s‖ := by
  have hU' := (show HasFDerivAt U (fderiv ℝ U 0) (Z 0) by
    simpa only [map_zero] using hU.hasFDerivAt).comp 0 Z.hasFDerivAt
  have hB' := (show HasFDerivAt B (fderiv ℝ B 0) (Z 0) by
    simpa only [map_zero] using hB.hasFDerivAt).comp 0 Z.hasFDerivAt
  have hdiff := hU'.add (hB'.clm_apply H.hasFDerivAt)
  have heq : D = (fderiv ℝ U 0).comp Z + (B 0).comp H := by
    apply (hD.congr_of_eventuallyEq hF.symm).unique
    simpa only [Function.comp_def, Pi.add_def, map_zero, add_zero] using hdiff
  let L := ‖Z‖ + ‖H‖ + 1
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨δ, hδ, hbound⟩ := Metric.eventually_nhds_iff_ball.mp
    (eventually_affine_highJet_remainder hU.hasFDerivAt hB.continuousAt (div_pos hε hL))
  refine ⟨δ, hδ, fun s hs hz => ?_⟩
  have he := hbound (Z s) (mem_ball_zero_iff.mpr hs) (H s)
  rw [hz, sub_self, zero_sub, norm_neg] at he
  rw [heq]
  change ‖fderiv ℝ U 0 (Z s) + B 0 (H s)‖ ≤ _
  calc
    _ ≤ ε / L * (‖Z s‖ + ‖H s‖) := he
    _ ≤ ε / L * (L * ‖s‖) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hε.le hL.le)
      calc
        _ ≤ ‖Z‖ * ‖s‖ + ‖H‖ * ‖s‖ := add_le_add (Z.le_opNorm _) (H.le_opNorm _)
        _ ≤ L * ‖s‖ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg s)
    _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hL)]

end Schauder.Analyticity
