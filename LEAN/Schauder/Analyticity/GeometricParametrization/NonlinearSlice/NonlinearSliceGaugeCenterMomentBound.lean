import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeQuantitativeBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeUniformCenterEstimate

/-! The center moment bound for the normal field of physical intersections. -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]

set_option maxHeartbeats 3700000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- In a prescribed physical root ball, the normal field at zero
trial parameters and its two gauge moments are bounded by the C⁰ size of the
horizontal perturbation. A smaller uniform chart smallness threshold
provides roots close enough to apply the center displacement estimate. -/
theorem exists_uniform_unitAnnulusCenterMomentBound
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (rMin rMax baseRadius : ℝ) (hrMin : 0 < rMin)
    (Θ : B × Γ → Vec d) (T : B × Γ → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) Θ)
        (U ×ˢ (A.param (C.index j)).source))
    (hT : ∀ j : Fin C.count,
      ContDiffOn ℝ ∞ (unitAnnulusAngularChartField A (C.index j) T)
        (U ×ˢ (A.param (C.index j)).source))
    (hModel : ∀ θ : Γ, Θ (0, θ) = θ.val ∧ T (0, θ) = 1)
    (G : Fin C.count → Set (ℝ × Vec l × Vec n)) (hG : ∀ j, IsOpen (G j))
    (hCore : ∀ j, unitAnnulusClosedChartCore C j rMin rMax baseRadius ⊆ G j)
    (η : ℝ) (hη : 0 < η) :
    ∃ ε gain : ℝ, 0 < ε ∧ 0 < gain ∧
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u ε) →
        ∀ ζ : ℝ, 0 ≤ ζ →
          (∀ j, ∀ p ∈ G j, ‖unitAnnulusHorizontalChartField A (C.index j) u p‖ ≤ ζ) →
          ∀ r ∈ Icc rMin rMax, ∀ y ∈ closedBall (0 : Vec n) baseRadius,
            ∀ f : C(Γ, Vec d),
              (∀ θ, ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, y)) η,
                UnitAnnulusPhysicalIsRoot Θ T u 0 0 (r, θ, y) z → f θ = z.2.2) →
              (∀ θ, ‖f θ‖ ≤ gain * ζ) ∧
                ‖unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A f)‖ ≤
                  ‖linkContinuousJetL A‖ * (gain * ζ) := by
  let S := unitAnnulusClosedPhysicalCore Γ n rMin rMax baseRadius
  obtain ⟨gain, ηc, hGain, hηc, hCenter⟩ :=
    exists_uniform_unitAnnulusPhysicalCenterDisplacementEstimate C hsphere rMin rMax baseRadius
      hrMin Θ T hModel G hG hCore
  let R := min ηc η
  have hR : 0 < R := lt_min hηc hη
  let Good (δ : ℝ) (x : UnitAnnulusPhysicalBase Γ n) : Prop :=
    ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
      (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u δ) →
      ∃ z ∈ ball (unitAnnulusPhysicalModel x) R, UnitAnnulusPhysicalIsRoot Θ T u 0 0 x z
  have hmono {δ δ' : ℝ} {x : UnitAnnulusPhysicalBase Γ n}
      (h : δ' ≤ δ) (hg : Good δ x) : Good δ' x :=
    fun u hu => hg u (fun j => (hu j).mono h)
  have hlocal (x₀ : UnitAnnulusPhysicalBase Γ n) (hx₀ : x₀ ∈ S) :
      ∃ δ : ℝ, 0 < δ ∧ ∃ O : Set (UnitAnnulusPhysicalBase Γ n), IsOpen O ∧ x₀ ∈ O ∧
        ∀ x ∈ O ∩ S, Good δ x := by
    obtain ⟨j, p, hr, hp, hθ, hxG⟩ :=
      exists_chart_at_unitAnnulusClosedPhysicalCore C hrMin G hCore hx₀
    obtain ⟨δ, hδ, O, hO, hcenter, hex⟩ :=
      exists_local_unitAnnulusPhysicalIntersection A hsphere (C.index j) p hp
        x₀.1 hr x₀.2.2 Θ T hU h0 (hΘ j) (hT j)
        (hModel (A.param (C.index j) p)).1 (hModel (A.param (C.index j) p)).2 (hG j) hxG R hR
    have hxEq : (x₀.1, A.param (C.index j) p, x₀.2.2) = x₀ :=
      Prod.ext rfl (Prod.ext hθ rfl)
    refine ⟨δ, hδ, O, hO, hxEq ▸ hcenter, ?_⟩
    intro x hx u hu
    exact hex x hx.1 u (hu j) 0 0 (by simpa only [norm_zero] using hδ)
      (by simpa only [norm_zero] using hδ)
  obtain ⟨ε, hε, hRoot⟩ := exists_uniform_threshold_of_local_open S
    (isCompact_unitAnnulusClosedPhysicalCore A n rMin rMax baseRadius) Good hmono hlocal
  refine ⟨ε, gain, hε, hGain, ?_⟩
  intro u hu ζ hζ hValue r hr y hy f hMatch
  have hf (θ : Γ) : ‖f θ‖ ≤ gain * ζ := by
    let x : UnitAnnulusPhysicalBase Γ n := (r, θ, y)
    have hx : x ∈ S := ⟨hr, mem_univ θ, hy⟩
    obtain ⟨z, hz, hZ⟩ := hRoot x hx u hu
    rw [hMatch θ z (ball_subset_ball (min_le_right ηc η) hz) hZ]
    exact hCenter x hx u ζ hζ hValue z (ball_subset_ball (min_le_left ηc η) hz) hZ
  exact ⟨hf, norm_unitAnnulusContinuousGaugeMoments_le A hsphere k f
    (mul_nonneg hGain.le hζ) hf⟩

end Schauder.Analyticity
