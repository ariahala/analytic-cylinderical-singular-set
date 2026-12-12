import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonRestrictedSliceSupport
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessOverlapGeometryCoverage
import Mathlib.Analysis.Calculus.MeanValue

/-! # Regularity on an enlarged aligned annulus -/

namespace Schauder.Analyticity

open Metric Set

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {M : VarifoldMeasure (d+n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- After restricting centers and scales, an enlarged aligned solid stays in
the region of regularity off the spine. It contains the original solid with
a uniform margin in the rescaled coordinates. -/
theorem SimonData.regular_of_mem_alignedAnnularCollar
    (h : SimonData chart M Φ b σ τ C ε bounds) (hτ : 0 < τ) (hSlope : C*ε ≤ 1/16)
    {y : Vec n} (hy : y ∈ ball 0 (τ/1024))
    (hRotation : ‖spineRotationCLM (fderiv ℝ Φ y) - 1‖ ≤ 1/32)
    {ρ : ℝ} (hρ : 0 < ρ) (hρSmall : ρ < τ/1024)
    {x : Vec (d+n)} (hx : x ∈ (weight M).support)
    (hCollar : let q := inverseSpineRotation (fderiv ℝ Φ y) (splitCoords d n x - (Φ y,y))
      (7/16)*ρ < ‖q.1‖ ∧ ‖q.1‖ < (9/4)*ρ ∧ ‖q.2‖ < (9/4)*ρ) :
    x ∈ regularSet (k+n) (weight M).support := by
  let Δ := splitCoords d n x - (Φ y,y)
  let a := inverseSpineRotation (fderiv ℝ Φ y) Δ
  have hCenter := mem_ball_zero_iff.mp hy
  have hyLarge : y ∈ ball 0 (2*τ) := ball_subset_ball (by linarith only [hτ]) hy
  have hLip {u v : Vec n} (hu : u ∈ ball 0 (2*τ)) (hv : v ∈ ball 0 (2*τ)) :
      ‖Φ v - Φ u‖ ≤ (1/16 : ℝ) * ‖v-u‖ := by
    refine ((convex_ball (0 : Vec n) (2*τ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (h.graph_c1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num))
      h.tilt_bound hu hv).trans ?_
    exact mul_le_mul_of_nonneg_right hSlope (norm_nonneg _)
  have hΦy : ‖Φ y‖ ≤ ‖y‖ := by
    have hValue := hLip (mem_ball_self (by positivity)) hyLarge
    rw [h.graph_zero, sub_zero, sub_zero] at hValue
    exact hValue.trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
  have hPert : ‖a-Δ‖ ≤ ‖Δ‖/16 := norm_inverseSpineRotation_sub_le_of_rotation_small hRotation Δ
  change (7/16)*ρ < ‖a.1‖ ∧ ‖a.1‖ < (9/4)*ρ ∧ ‖a.2‖ < (9/4)*ρ at hCollar
  have hA : ‖a‖ < (9/4)*ρ := max_lt hCollar.2.1 hCollar.2.2
  have hTri : ‖Δ‖ ≤ ‖Δ-a‖ + ‖a‖ := by
    simpa only [sub_add_cancel] using norm_add_le (Δ-a) a
  rw [norm_sub_rev Δ a] at hTri
  have hΔ : ‖Δ‖ < (12/5)*ρ := by linarith only [hPert,hA,hTri]
  have hP : ‖(Φ y,y)‖ ≤ ‖y‖ := max_le hΦy le_rfl
  have hOrig : ‖splitCoords d n x‖ < τ/128 := by
    have hSum := norm_add_le Δ (Φ y,y)
    change ‖splitCoords d n x - (Φ y,y) + (Φ y,y)‖ ≤ ‖Δ‖ + ‖(Φ y,y)‖ at hSum
    rw [sub_add_cancel] at hSum
    linarith only [hSum,hΔ,hP,hCenter,hρSmall,hτ]
  have hBox : splitCoords d n x ∈ box d n ((τ/64)/2) := by
    exact ⟨mem_ball_zero_iff.mpr (by linarith only [hOrig,norm_fst_le (splitCoords d n x)]),
      mem_ball_zero_iff.mpr (by linarith only [hOrig,norm_snd_le (splitCoords d n x)])⟩
  apply h.regular_of_support_small_box_of_off_graph (show 0 < τ/64 by positivity) le_rfl hx hBox
  intro hOn
  let z := (splitCoords d n x).2
  have hz : z ∈ ball 0 (2*τ) :=
    ball_subset_ball (by linarith only [hτ]) hBox.2
  have hRadial : ‖Δ.1‖ ≤ (1/16 : ℝ) * ‖Δ‖ := by
    change ‖(splitCoords d n x).1 - Φ y‖ ≤ _
    rw [hOn]
    exact (hLip hyLarge hz).trans (mul_le_mul_of_nonneg_left (norm_snd_le Δ) (by norm_num))
  have hRadialPert := (norm_fst_le (a-Δ)).trans hPert
  have hRadialTri : ‖a.1‖ ≤ ‖(a-Δ).1‖ + ‖Δ.1‖ := by
    simpa only [Prod.fst_sub, sub_add_cancel] using norm_add_le (a.1-Δ.1) Δ.1
  linarith only [hRadial,hRadialPert,hRadialTri,hΔ,hCollar.1,hρ]

end Schauder.Analyticity
