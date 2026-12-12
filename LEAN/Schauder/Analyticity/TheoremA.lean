import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.AnalyticLinkFamily

/-! # Theorem A — analyticity of cylindrical singular strata

Statement targets for `thm:introduction-main` in `manuscript.tex`, starting
from the conclusions of `prop:Simon-package`. The analytic upgrade uses the
same graph and the same normalized link parameter supplied by that proposition.
-/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

noncomputable section

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The geometric and analytic conclusions of Theorem A on a single radius τ.
The two set identities are in U_(τ/2), while the tangent and analyticity
conclusions hold on the full open ball B_τ. -/
structure AnalyticCylindricalStratum (chart : NormalizedLinkChart A k)
    (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain)
    (τ : ℝ) : Prop where
  radius_pos : 0 < τ
  analytic_graph : AnalyticOnNhd ℝ Φ (ball 0 τ)
  graph_zero : Φ 0 = 0
  tilt_zero : fderiv ℝ Φ 0 = 0
  singular_eq_density :
    (splitCoords d n '' ((weight M).support \ regularSet (k + n) (weight M).support)) ∩ box d n (τ / 2) =
    (splitCoords d n '' densityStratum (k + n) M (surfaceVarifold (k + n) (modelCylinder Γ n))) ∩ box d n (τ / 2)
  density_eq_graph :
    (splitCoords d n '' densityStratum (k + n) M (surfaceVarifold (k + n) (modelCylinder Γ n))) ∩ box d n (τ / 2) =
    stratumGraph Φ τ ∩ box d n (τ / 2)
  tangent_unique : ∀ y ∈ ball 0 τ,
    tangents (k + n) M ((splitCoords d n).symm (Φ y, y)) =
      {surfaceVarifold (k + n) (cylinderAt chart Φ b y)}
  link_zero : (b 0).val = 0
  analytic_parameters : AnalyticOnNhd ℝ (fun y => (fderiv ℝ Φ y, (b y).val)) (ball 0 τ)

/-- The analytic upgrade for a fixed model and normalized chart. Simon's class
enters through its uniform constants, all quantified before the smallness
threshold. The threshold applies to every surface and every supplied witness. -/
def theoremAFromSimon (chart : NormalizedLinkChart A k) (n : ℕ) : Prop :=
  ∀ (σ τS C : ℝ) (bound : ℕ → ℝ → ℝ), 0 < σ → σ < 1 → 0 < τS → τS < 1 / 32 →
    0 < C → (∀ j : ℕ, 2 ≤ j → ∀ γ : ℝ, 0 < γ → γ < 1 → 0 < bound j γ) →
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (ε : ℝ) (M : VarifoldMeasure (d + n))
      (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 < ε → ε ≤ ε₀ → IsMultiplicityOneStationary (k + n) M →
      InitiallyClose (k + n) M Γ ε → SimonData chart M Φ b σ τS C ε bound →
      ∃ τ : ℝ, τ ≤ τS ∧ AnalyticCylindricalStratum chart M Φ b τ

/-- Statement of Theorem A relative to Simon's cylindrical theorem. The model's
analytic link chart is chosen independently of the surface. Constructing the
chart from directional integrability is part of this target. -/
def theoremA : Prop :=
  ∀ (k m n : ℕ), 2 ≤ k → 1 ≤ m → 1 ≤ n →
    ∀ (Γ : Set (Vec (k + m))) (A : LinkAtlas (k - 1) Γ),
      is_minimal_cone_link A → DegreeOneIntegrable A k →
      ∃ chart : NormalizedLinkChart A k, IsAnalyticLinkFamily chart ∧ theoremAFromSimon chart n

end

end Schauder.Analyticity
