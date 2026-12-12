import Schauder.Geometry.Link.Charts.LinkCone
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.LinearAlgebra.Trace

/-! # Euclidean varifolds used in the statement of Theorem A

A plane is represented by its orthogonal projection. Measures can therefore be
tested on position–matrix space. The multiplicity-one surface condition below
fixes both the weight and the plane component. All metric operations here use
the Euclidean norm on the full ambient space. -/

namespace Schauder.Analyticity

open MeasureTheory Set Filter Metric
open scoped NNReal ENNReal Topology ContDiff

noncomputable section

abbrev PlaneMatrix (D : ℕ) := Vec D →L[ℝ] Vec D
abbrev VarifoldMeasure (D : ℕ) := Measure (Vec D × PlaneMatrix D)

variable {D : ℕ}

/-- The spatial marginal of a varifold. -/
def weight (M : VarifoldMeasure D) : Measure (Vec D) := M.map Prod.fst

/-- Embedded smooth points, tested in the relative topology of the entire support. -/
def regularSet (N : ℕ) (S : Set (Vec D)) : Set (Vec D) :=
  {x | ∃ hx : x ∈ S, is_smooth_embedded_point N (⟨x, hx⟩ : S)}

/-- The smooth tangent plane in projection coordinates, used only at regular points. -/
def tangentProjection (S : Set (Vec D)) (x : Vec D) : PlaneMatrix D :=
  (Submodule.span ℝ (tangentConeAt ℝ S x)).starProjection

/-- Euclidean Hausdorff area normalized to Lebesgue measure on an N-plane. -/
def hausdorffArea (N : ℕ) : Measure (Vec D) :=
  let unitBall := ball (0 : Vec N) 1
  let scale := volume unitBall / (μH[(N : ℝ)] : Measure (Vec N)) unitBall
  scale • (μH[(N : ℝ)] : Measure (Vec D))

/-- Multiplicity-one varifold induced by the smooth locus of an embedded set. -/
def surfaceVarifold (N : ℕ) (S : Set (Vec D)) : VarifoldMeasure D :=
  ((hausdorffArea N).restrict (regularSet N S)).map (fun x => (x, tangentProjection S x))

/-- Vanishing of the first variation for compactly supported C¹ ambient fields. -/
def Stationary (M : VarifoldMeasure D) : Prop :=
  ∀ X : Vec D → Vec D, ContDiff ℝ 1 X → HasCompactSupport X →
    let divergence := fun z : Vec D × PlaneMatrix D =>
      LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)
    Integrable divergence M ∧ (∫ z, divergence z ∂M) = 0

/-- The surface class needed after receiving Simon's geometric conclusions. -/
def IsMultiplicityOneStationary (N : ℕ) (M : VarifoldMeasure D) : Prop :=
  IsLocallyFiniteMeasure (weight M) ∧ M = surfaceVarifold N (weight M).support ∧ Stationary M

/-- Varifold blow-up at p. Positive homotheties leave the plane unchanged
and rescale the mass by r⁻ᴺ. Only positive radii enter the tangent relation. -/
def blowup (N : ℕ) (M : VarifoldMeasure D) (p : Vec D) (r : ℝ) : VarifoldMeasure D :=
  (ENNReal.ofReal r ^ N)⁻¹ • M.map (fun z => (r⁻¹ • (z.1 - p), z.2))

/-- The set of tangent varifolds: subsequential vague limits of Euclidean
blow-ups, tested against continuous compactly supported functions. -/
def tangents (N : ℕ) (M : VarifoldMeasure D) (p : Vec D) : Set (VarifoldMeasure D) :=
  {W | IsLocallyFiniteMeasure W ∧ ∃ r : ℕ → ℝ,
    (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ f : Vec D × PlaneMatrix D → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∫ z, f z ∂(blowup N M p (r i))) atTop (𝓝 (∫ z, f z ∂W))}

/-- The defining finite density limit at a point. -/
def HasAreaDensity (N : ℕ) (μ : Measure (Vec D)) (p : Vec D) (θ : ℝ≥0) : Prop :=
  Tendsto (fun r : ℝ => μ (ball p r) / (volume (ball (0 : Vec N) 1) * ENNReal.ofReal r ^ N))
    (𝓝[>] 0) (𝓝 (θ : ℝ≥0∞))

/-- Points of the support with density at least the model density at the vertex. -/
def densityStratum (N : ℕ) (M model : VarifoldMeasure D) : Set (Vec D) :=
  {p ∈ (weight M).support | ∃ θ θ₀, HasAreaDensity N (weight M) p θ ∧
    HasAreaDensity N (weight model) 0 θ₀ ∧ θ₀ ≤ θ}

/-- Squared height excess relative to an affine comparison cylinder. -/
def heightExcessSq (N : ℕ) (μ : Measure (Vec D)) (K : Set (Vec D))
    (p : Vec D) (r : ℝ) : ℝ≥0∞ :=
  (∫⁻ x in ball p r, Metric.infEDist x K ^ 2 ∂μ) / ENNReal.ofReal r ^ (N + 2)

end

end Schauder.Analyticity
