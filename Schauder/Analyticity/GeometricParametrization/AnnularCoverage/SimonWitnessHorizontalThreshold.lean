import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessRotation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.SimonLinkFamilyIdentification

/-! # A common smallness threshold on the witness annuli -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The small-tilt operator bound, the normalized link neighborhood, and
the rescaled height bound hold simultaneously, with one excess threshold
fixed before the center, scale, and witness. -/
theorem exists_simonHorizontalInputThreshold (d n : ℕ) (K : ℝ) (hK : 0 < K)
    (bound : ℕ → ℝ → ℝ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {Γ : Set (Vec d)} {A : LinkAtlas l Γ} (chart : NormalizedLinkChart A k)
        (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain) (σ τ ε : ℝ),
        0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
          ‖(b y).val‖ < r ∧ ‖spineRotationCLM (fderiv ℝ Φ y) - 1‖ ≤ s ∧
          bound 2 (1/2) * ε * ρ ^ σ ≤ s := by
  have hclose := (tendsto_spineRotationCLM_zero (d := d) (n := n)) (ball_mem_nhds _ hs)
  obtain ⟨a, ha, hnear⟩ := Metric.mem_nhds_iff.mp hclose
  let D := |bound 2 (1/2)| + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨min (min r a / (2*K)) (s/D), lt_min (div_pos (lt_min hr ha) (by positivity)) (div_pos hs hD), ?_⟩
  intro Γ A chart M Φ b σ τ ε hσ hτ hτ₁ hε hε' hSimon y hy ρ hρ hρτ
  have hy₂ : y ∈ ball (0 : Vec n) (2*τ) := ball_subset_ball (by linarith) hy
  have hεK := (le_div_iff₀ (by positivity : 0 < 2*K)).mp (hε'.trans (min_le_left _ _))
  have hrK : K * ε < r := by linarith only [hεK.trans (min_le_left _ _), hr]
  have haK : K * ε < a := by linarith only [hεK.trans (min_le_right _ _), ha]
  have hyσ := Real.rpow_le_one (norm_nonneg y) ((mem_ball_zero_iff.mp hy).le.trans hτ₁) hσ
  have hρσ := Real.rpow_le_one hρ.le (by linarith only [hρτ,hτ₁]) hσ
  refine ⟨((hSimon.norm_linkParameter_le hτ hy₂).trans
    (mul_le_of_le_one_right (mul_nonneg hK.le hε) hyσ)).trans_lt hrK, ?_, ?_⟩
  · have h := hnear (mem_ball_zero_iff.mpr ((hSimon.tilt_bound y hy₂).trans_lt haK))
    change spineRotationCLM (fderiv ℝ Φ y) ∈ ball 1 s at h
    simpa only [dist_eq_norm] using (mem_ball.mp h).le
  · have hbound : bound 2 (1/2) ≤ D := (le_abs_self _).trans (by dsimp [D]; linarith)
    calc
      bound 2 (1/2) * ε * ρ ^ σ ≤ (D * ε) * ρ ^ σ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbound hε) (Real.rpow_nonneg hρ.le _)
      _ ≤ D * ε := mul_le_of_le_one_right (mul_nonneg hD.le hε) hρσ
      _ ≤ s := by simpa only [mul_comm] using (le_div_iff₀ hD).mp (hε'.trans (min_le_right _ _))

end Schauder.Analyticity
