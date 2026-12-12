import Schauder.Analyticity.Deduction.TheoremAFromStationaryFactorialBounds
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyTheoremA
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusUniformMass

/-! # Theorem A from the supplied Simon conclusions -/

namespace Schauder.Analyticity

open Set Metric

/-- Theorem A for a multiplicity-one stationary varifold with the supplied
conclusions of Simon’s cylindrical theorem. The model chart and the excess
threshold are fixed before the choice of surface. -/
theorem theoremA_proved : theoremA := by
  intro k m n hk hm hn
  cases k with
  | zero => omega
  | succ l =>
    intro Γ A hc hint
    have hl : 0 < l := by omega
    have hsphere (ξ : Γ) : ‖ξ.val‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hc.1.2.1 ξ.property)
    obtain ⟨chart, hChart⟩ := exists_analyticNormalizedLinkChart A (k := l+1) rfl hl hc hint
    refine ⟨chart, hChart, ?_⟩
    intro σ τS K bounds hσ hσ₁ hτS hτS₁ hK _
    obtain ⟨εCover, hεCover, hCover⟩ :=
      chart.exists_excess_threshold_hasCoveredSimonAnnuli (n := n) hsphere rfl K hK bounds
    obtain ⟨εTrace, hεTrace, hTrace⟩ :=
      chart.exists_excess_threshold_analyticCylindricalStratum_of_covered_stationary
        hl hm hn hc hint K hK bounds hσ hσ₁
    refine ⟨min εCover εTrace, lt_min hεCover hεTrace, ?_⟩
    intro ε M Φ b hε hsmall hM _ hSimon
    obtain ⟨τ, hτ, hData, hCovered⟩ := hCover hσ hτS (by linarith only [hτS₁]) hε.le
      (hsmall.trans (min_le_left _ _)) hSimon hM
    have hτ₂ : 2 * τ ≤ 1 := by linarith only [hτ.2, hτS₁]
    have hτS' : τ / 64 ≤ τS := by linarith only [hτ.2, hτS]
    exact ⟨τ / 64, hτS', hTrace hτ.1 hτ₂ hε.le (hsmall.trans (min_le_right _ _)) hData hM hCovered⟩

end Schauder.Analyticity
