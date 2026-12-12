import Schauder.Estimates.Exceptional.ExceptionalBlowupCompactness
import Schauder.Estimates.Exceptional.ExceptionalBlowupLimitEquation

/-! Extraction of the homogeneous subsequential limit in the proof of Proposition 4.7. -/

namespace Schauder

open Filter Metric Set
open scoped Topology

/-- Values, first derivatives, and second derivatives for the compactness
argument, with all three components extracted along one subsequence. -/
noncomputable def exceptionalBlowupJets {n : ℕ} (u : Point n → ℝ) (x : Point n) :
    ℝ × (Point n →L[ℝ] ℝ) × (Point n →L[ℝ] (Point n →L[ℝ] ℝ)) :=
  (u x, fderiv ℝ u x, fderiv ℝ (fderiv ℝ u) x)

/-- Interior bounds on the exhausting domains give a homogeneous limit
with local convergence of values and the correct second-order equation. -/
theorem exists_exceptional_homogeneous_blowup_limit {n k : ℕ} {c α : ℝ}
    {Ω : Set (Point n)} (hΩ : IsOpen Ω) (hα : 0 < α) (u f : ℕ → Point n → ℝ)
    (hreg : ∀ x ∈ Ω, ∃ U ∈ 𝓝 x, ∀ᶠ j in atTop, ∀ y ∈ U, ContDiffAt ℝ 2 (u j) y)
    (hbd : ∀ x ∈ Ω, ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ j in atTop, ‖exceptionalBlowupJets (u j) x‖ ≤ M)
    (hlocal : ∀ x ∈ Ω, ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ᶠ j in atTop,
      ∀ y ∈ ball x r ∩ Ω,
        dist (exceptionalBlowupJets (u j) x) (exceptionalBlowupJets (u j) y) ≤ M * dist x y ^ α)
    (hEq : ∀ x ∈ Ω, ∀ᶠ j in atTop,
      normalizedSuperlinearBase k (u j) x + c * u j x = f j x)
    (hf : ∀ x ∈ Ω, Tendsto (fun j => f j x) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : Point n → ℝ,
      TendstoLocallyUniformlyOn (fun j => u (φ j)) v atTop Ω ∧
      ContDiffOn ℝ 2 v Ω ∧ ∀ x ∈ Ω, normalizedSuperlinearBase k v x + c * v x = 0 := by
  obtain ⟨φ, hφ, J, hJ⟩ := exists_tendstoLocallyUniformlyOn_subseq_of_eventually_local_holder hΩ hα
    (fun j => exceptionalBlowupJets (u j)) hbd hlocal
  have hv := uniformContinuous_fst.comp_tendstoLocallyUniformlyOn hJ
  have hD := uniformContinuous_snd.comp_tendstoLocallyUniformlyOn hJ
  have hG := uniformContinuous_fst.comp_tendstoLocallyUniformlyOn hD
  have hH := uniformContinuous_snd.comp_tendstoLocallyUniformlyOn hD
  refine ⟨φ, hφ, Prod.fst ∘ J, hv, ?_⟩
  refine exceptional_equation_of_locallyUniform_jet_limits hΩ (u := fun j => u (φ j))
    (f := fun j => f (φ j)) ?_ hv hG hH ?_ ?_
  · intro x hx
    obtain ⟨U, hU, htail⟩ := hreg x hx
    exact ⟨U, hU, hφ.tendsto_atTop.eventually htail⟩
  · intro x hx
    exact hφ.tendsto_atTop.eventually (hEq x hx)
  · intro x hx
    exact (hf x hx).comp hφ.tendsto_atTop

end Schauder
