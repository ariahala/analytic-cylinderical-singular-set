import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAreaCells
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Smooth angular integrals on the precompact link partition -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ContDiff ENNReal

open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The disjoint measurable cell of the restricted angular chart, expressed
in the original Euclidean angular coordinates. -/
noncomputable def simonPrecompactAngularCell (D : AnnularChartCover A) (i : Fin D.count) :
    Set (Vec l) := (momentCoverAtlas D).integrationCell i

theorem measurableSet_simonPrecompactAngularCell (D : AnnularChartCover A) (i : Fin D.count) :
    MeasurableSet (simonPrecompactAngularCell D i) :=
  (momentCoverAtlas D).measurableSet_integrationCell i

theorem simonPrecompactAngularCell_subset_closedBall (D : AnnularChartCover A) (i : Fin D.count) :
    simonPrecompactAngularCell D i ⊆ closedBall (D.center i) (D.radius i) :=
  fun _ hx => ball_subset_closedBall hx.1.2

theorem closedBall_subset_simonAngularSource (D : AnnularChartCover A) (i : Fin D.count) :
    closedBall (D.center i) (D.radius i) ⊆ (A.param (D.index i)).source :=
  (closedBall_subset_closedBall (by linarith only [(D.good i).1])).trans (D.good i).2

/-- Integration over one angular cell preserves every order of regularity of
a jointly smooth coefficient on the original chart. -/
theorem contDiffOn_integral_simonPrecompactAngularCell (D : AnnularChartCover A) (i : Fin D.count)
    {m : ℕ∞} {B : Set (Point n)} (hB : IsOpen B) {g : Point n × Vec l → ℝ}
    (hg : ContDiffOn ℝ m g (B ×ˢ (A.param (D.index i)).source)) :
    ContDiffOn ℝ m (fun p => ∫ a in simonPrecompactAngularCell D i, g (p,a)) B := by
  have hcell := simonPrecompactAngularCell_subset_closedBall D i
  exact ContDiffOn.parametric_integral (μ := volume) (f := fun p a => g (p,a)) hB
    (isCompact_closedBall _ _) hcell
    (hg.mono (Set.prod_mono Subset.rfl (closedBall_subset_simonAngularSource D i)))
    ((measure_mono hcell).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

/-- A coefficient continuous on a compact base times an angular coordinate
chart is integrable on its product with the precompact partition cell. -/
theorem integrableOn_simonPrecompactAngularCell (D : AnnularChartCover A) (i : Fin D.count)
    {B K : Set (Point n)} (hBK : B ⊆ K) (hK : IsCompact K) {g : Point n × Vec l → ℝ}
    (hg : ContinuousOn g (K ×ˢ (A.param (D.index i)).source)) :
    IntegrableOn g (B ×ˢ simonPrecompactAngularCell D i) :=
  ((hg.mono (Set.prod_mono Subset.rfl (closedBall_subset_simonAngularSource D i))).integrableOn_compact
    (hK.prod (isCompact_closedBall _ _))).mono_set
    (Set.prod_mono hBK (simonPrecompactAngularCell_subset_closedBall D i))

end Schauder.Analyticity
