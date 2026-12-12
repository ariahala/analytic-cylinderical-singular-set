import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusRankFromSmallness
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.SimonLinkFamilyIdentification
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessAnnularFamily

/-! # A common excess threshold for the selected annular charts -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- One excess threshold bounds the scaled heights and gives full rank on
every controlled annular chart from the Simon data. The threshold is chosen
before the surface, spine point, and scale. -/
theorem NormalizedLinkChart.exists_excess_threshold_controlledAnnulus_fullRank
    (chart : NormalizedLinkChart A k) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {σ τ ε : ℝ},
      0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      SimonData chart M Φ b σ τ K ε bounds → ∀ c : SimonAnnularCenter n τ,
      ∀ raw : SimonAnnularGraph chart M Φ b bounds ε σ c.val,
        bounds 2 (1/2) * ε * c.val.1 ^ σ ≤ 1/16 ∧
        ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
          x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
            Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2)) := by
  obtain ⟨r, e, hr, he, hRank⟩ := chart.exists_controlledAnnulus_fullRank_of_small (n := n) hs
  let B := max 1 (bounds 2 (1/2))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  have hTol : 0 < min e (1/16) := lt_min he (by norm_num)
  refine ⟨min (r / (2 * K)) (min e (1/16) / (2 * B)),
    lt_min (div_pos hr (by positivity)) (div_pos hTol (by positivity)), ?_⟩
  intro M Φ b σ τ ε hσ hτ hτ₁ hε hsmall hData c raw
  have hy : c.val.2 ∈ ball (0 : Vec n) τ := c.property.2
  have hy₁ : ‖c.val.2‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le.trans hτ₁
  have hy₂ : c.val.2 ∈ ball (0 : Vec n) (2 * τ) :=
    ball_subset_ball (by linarith only [hτ]) hy
  have hKε : ε * (2 * K) ≤ r :=
    (le_div_iff₀ (by positivity : 0 < 2 * K)).mp (hsmall.trans (min_le_left _ _))
  have hLabel : ‖(b c.val.2).val‖ < r :=
    (hData.norm_linkParameter_le hτ hy₂).trans_lt <|
      (mul_le_of_le_one_right (mul_nonneg hK.le hε) (Real.rpow_le_one (norm_nonneg _) hy₁ hσ)).trans_lt
        (by linarith only [hKε, hr])
  have hρ : 0 < c.val.1 := c.property.1.1
  have hρ₁ : c.val.1 ≤ 1 := by linarith only [c.property.1.2, hτ₁]
  have hBε : ε * (2 * B) ≤ min e (1/16) :=
    (le_div_iff₀ (by positivity : 0 < 2 * B)).mp (hsmall.trans (min_le_right _ _))
  have hHeight : bounds 2 (1/2) * ε * c.val.1 ^ σ < min e (1/16) := calc
    _ ≤ B * ε * c.val.1 ^ σ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hε)
        (Real.rpow_nonneg hρ.le _)
    _ ≤ B * ε :=
      mul_le_of_le_one_right (mul_nonneg hB.le hε) (Real.rpow_le_one hρ.le hρ₁ hσ)
    _ < min e (1/16) := by linarith only [hBε, hTol]
  exact ⟨hHeight.le.trans (min_le_right _ _),
    hRank raw hρ hLabel (hHeight.trans_le (min_le_left _ _))⟩

end Schauder.Analyticity
