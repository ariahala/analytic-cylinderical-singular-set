import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonBlowupCompactMassBound
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonFullRescalingMass
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.UniformCompactMassDamping
import Schauder.Analyticity.Foundations.SharedAnalysis.VagueCompactnessWithDensity

/-! # Vague compactness and full convergence at Simon centers -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {D N : ℕ} {M W : VarifoldMeasure D} {p : Vec D}

/-- Stationary blow-ups at a fixed point are vaguely sequentially precompact along every
positive sequence of scales tending to zero. -/
theorem IsMultiplicityOneStationary.exists_subseq_vague_limit_blowup
    (hM : IsMultiplicityOneStationary N M) (p : Vec D) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (hlim : Tendsto r atTop (𝓝 0)) :
    ∃ (m : ℕ → ℕ) (V : VarifoldMeasure D), StrictMono m ∧ IsLocallyFiniteMeasure V ∧
      ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ q, f q ∂blowup N M p (r (m i))) atTop (𝓝 (∫ q, f q ∂V)) := by
  obtain ⟨B,hB,hMass⟩ := hM.exists_uniform_blowup_closedBall_mass_bound p r hr hlim
  let μ (i : ℕ) := blowup N M p (r i)
  obtain ⟨w,C,hw,hPos,hC,hTotal,hTail⟩ :=
    exists_positive_continuous_damping_of_uniform_closedBall_mass μ B hB hMass
  refine exists_subseq_vague_limit_of_withDensity_lt_top_and_uniform_compact_tails μ w hw hPos hC hTotal ?_
  intro ε hε
  obtain ⟨R,hR⟩ := hTail ε hε
  exact ⟨closedBall 0 R, isCompact_closedBall _ _, hR⟩

/-- A stationary varifold with a unique tangent converges to it through all positive
blow-ups at that center. -/
theorem IsMultiplicityOneStationary.tendsto_integral_blowup_of_tangents_eq_singleton
    (hM : IsMultiplicityOneStationary N M) (hUnique : tangents N M p = {W}) :
    ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun ρ => ∫ q, f q ∂blowup N M p ρ) (𝓝[>] 0) (𝓝 (∫ q, f q ∂W)) :=
  tendsto_integral_blowup_of_tangents_eq_singleton_of_subseq hUnique
    (hM.exists_subseq_vague_limit_blowup p)

/-- The selected cylinder in `SimonData` is the vague limit through all positive scales
at each fixed spine point. -/
theorem SimonData.tendsto_integral_blowup_cylinderAt
    {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {chart : NormalizedLinkChart A k}
    {M : VarifoldMeasure (d + n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
    {σ τ S ε : ℝ} {bounds : ℕ → ℝ → ℝ}
    (hSimon : SimonData chart M Φ b σ τ S ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    {y : Vec n} (hy : y ∈ ball 0 (2 * τ)) :
    let p := (splitCoords d n).symm (Φ y, y)
    let W := surfaceVarifold (k + n) (cylinderAt chart Φ b y)
    ∀ f : Vec (d + n) × PlaneMatrix (d + n) → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun ρ => ∫ q, f q ∂blowup (k + n) M p ρ) (𝓝[>] 0) (𝓝 (∫ q, f q ∂W)) :=
  hM.tendsto_integral_blowup_of_tangents_eq_singleton (hSimon.tangent_unique y hy)

end Schauder.Analyticity
