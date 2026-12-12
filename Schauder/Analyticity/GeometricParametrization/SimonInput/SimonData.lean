import Schauder.Analyticity.Foundations.ModelCone.Varifold
import Schauder.Analyticity.Foundations.StandingHypotheses.LinkModel
import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison

/-! # Geometric input for the analytic upgrade

`SimonData` spells out the three conclusions of the cylindrical theorem,
`prop:Simon-package` in `manuscript.tex`. Distances, masses and blow-ups use
full Euclidean space. The split coordinates are used for graphs and boxes.
-/

namespace Schauder.Analyticity

open Set Metric MeasureTheory
open scoped NNReal ENNReal ContDiff

noncomputable section

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

abbrev splitCoords (d n : ℕ) : Vec (d + n) ≃L[ℝ] Vec d × Vec n :=
  EuclideanSpace.finAddEquivProd

def box (d n : ℕ) (r : ℝ) : Set (Vec d × Vec n) :=
  ball 0 r ×ˢ ball 0 r

def stratumGraph (Φ : Vec n → Vec d) (r : ℝ) : Set (Vec d × Vec n) :=
  (fun y => (Φ y, y)) '' ball 0 r

def modelCylinder (Γ : Set (Vec d)) (n : ℕ) : Set (Vec (d + n)) :=
  (splitCoords d n) ⁻¹' (radialCone Γ ×ˢ univ)

def cylinderAt (chart : NormalizedLinkChart A k) (Φ : Vec n → Vec d)
    (b : Vec n → chart.domain) (y : Vec n) : Set (Vec (d + n)) :=
  (splitCoords d n) ⁻¹' centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val

/-- The two initial height-excess bounds and origin normalization of Hypothesis 2.2. -/
def InitiallyClose (N : ℕ) (M : VarifoldMeasure (d + n)) (Γ : Set (Vec d)) (ε : ℝ) : Prop :=
  let K := modelCylinder Γ n
  let model := surfaceVarifold N K
  heightExcessSq N (weight M) K 0 2 ≤ ENNReal.ofReal ε ^ 2 ∧
  heightExcessSq N ((hausdorffArea N).restrict K) (weight M).support 0 2 ≤ ENNReal.ofReal ε ^ 2 ∧
  0 ∈ densityStratum N M model ∧ model ∈ tangents N M 0

/-- Proposition 2.6(i)–(iii), taking the normalized graph and link coordinates as data.
The componentwise bounds give the maximum convention for the C¹,σ norm. -/
structure SimonData (chart : NormalizedLinkChart A k) (M : VarifoldMeasure (d + n))
    (Φ : Vec n → Vec d) (b : Vec n → chart.domain) (σ τS C ε : ℝ)
    (bound : ℕ → ℝ → ℝ) : Prop where
  density_graph : (splitCoords d n '' densityStratum (k + n) M
      (surfaceVarifold (k + n) (modelCylinder Γ n))) ∩ box d n (2 * τS) =
    stratumGraph Φ (2 * τS)
  graph_c1 : ContDiffOn ℝ 1 Φ (ball 0 (2 * τS))
  graph_zero : Φ 0 = 0
  tilt_zero : fderiv ℝ Φ 0 = 0
  link_zero : (b 0).val = 0
  graph_bound : ∀ y ∈ ball 0 (2 * τS), ‖Φ y‖ ≤ C * ε
  tilt_bound : ∀ y ∈ ball 0 (2 * τS), ‖fderiv ℝ Φ y‖ ≤ C * ε
  parameters_holder : ∀ y ∈ ball 0 (2 * τS), ∀ z ∈ ball 0 (2 * τS),
    ‖(fderiv ℝ Φ y, (b y).val) - (fderiv ℝ Φ z, (b z).val)‖ ≤ C * ε * dist y z ^ σ
  tangent_unique : ∀ y ∈ ball 0 (2 * τS),
    tangents (k + n) M ((splitCoords d n).symm (Φ y, y)) =
      {surfaceVarifold (k + n) (cylinderAt chart Φ b y)}
  excess_decay : ∀ y ∈ ball 0 τS, ∀ ρ : ℝ, 0 < ρ → ρ < τS →
    let p := (splitCoords d n).symm (Φ y, y)
    heightExcessSq (k + n) (weight M) {x | x - p ∈ cylinderAt chart Φ b y} p ρ ≤
      ENNReal.ofReal (C * ε * ρ ^ σ) ^ 2
  annular : AnnularComparison A (fun q => linkDirection (chart.height q).val) b
    (fun y x => inverseSpineRotation (fderiv ℝ Φ y) (x - (Φ y, y)))
    (splitCoords d n '' (weight M).support)
    (splitCoords d n '' regularSet (k + n) (weight M).support) τS ε σ bound

end

end Schauder.Analyticity
