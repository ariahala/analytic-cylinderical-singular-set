import Schauder.Analyticity.ProjectedSystem.HighMode.SimonLinkAngularAdjoint
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

/-! # The angular partition weight in Euclidean coordinates -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

/-- In the supporting chart the partition weight divided by the link density
extends to a smooth scalar supported in the closed core. -/
theorem AnnularChartCover.exists_chartAdjointSobolevCutoff (D : AnnularChartCover A)
    (i : Fin D.count) :
    let e := A.param (D.index i)
    ∃ weight : Vec l → ℝ, ContDiff ℝ ∞ weight ∧
      tsupport weight ⊆ closedBall (D.center i) (D.radius i) ∧
      ∀ x ∈ e.source, weight x =
        D.angularAdjointPartition i (e x) / Real.sqrt (linkChartMetric e x).det := by
  let e := A.param (D.index i)
  letI := A.chartedSpace
  letI := A.isManifold
  let ρ : Γ → ℝ := D.angularAdjointPartition i
  let μ (x : Vec l) := Real.sqrt (linkChartMetric e x).det
  let K := closedBall (D.center i) (D.radius i)
  have hK : K ⊆ e.source := closedBall_subset_simonAngularSource D i
  obtain ⟨_, χ, _, _, hχ⟩ := D.exists_holderApproximationCover
  have hsupp : tsupport (χ i) ⊆ e.source :=
    (hχ i).2.2.2.2.2.trans (ball_subset_closedBall.trans (D.good i).2)
  let weight (x : Vec l) := χ i x * (ρ (e x) / μ x)
  have hρzero (x : Vec l) (hx : x ∈ e.source) (hxK : x ∉ K) : ρ (e x) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro he
    obtain ⟨y, hy, hey⟩ := D.angularAdjointPartition_subordinate i he
    have hyK : y ∈ K := ball_subset_closedBall hy
    exact hxK (e.injOn (hK hyK) hx hey ▸ hyK)
  have heq (x : Vec l) (hx : x ∈ e.source) : weight x = ρ (e x) / μ x := by
    by_cases h : x ∈ K
    · simp only [weight, (hχ i).2.2.1 h, one_mul]
    · simp [weight, hρzero x hx h]
  refine ⟨weight, contDiff_iff_contDiffAt.mpr ?_, ?_, heq⟩
  · intro x
    by_cases hx : x ∈ e.source
    · have hρ := (D.angularAdjointPartition i).contMDiff.contMDiffAt.comp x (A.contMDiffAt_param hx)
      have hμ := (contDiffOn_chartDensity A (D.index i)).contDiffAt (e.open_source.mem_nhds hx)
      have hp := (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
      exact (hχ i).1.contDiffAt.mul (hρ.contDiffAt.div hμ hp)
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsupp h))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      simp [weight, show χ i y = 0 from hy]
  · apply closure_minimal _ isClosed_closedBall
    intro x hx
    by_contra he
    by_cases hxs : x ∈ e.source
    · exact hx (by simp [weight, hρzero x hxs he])
    · exact hx (by simp [weight, image_eq_zero_of_notMem_tsupport (fun h => hxs (hsupp h))])

/-- The chart's matrix coefficient for gluing projects to the spherical
normal fiber and has the same compact support as the scalar weight. -/
theorem LinkAtlas.contDiff_chartSupportedNormalProjection (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (weight : Vec l → ℝ)
    (hWeight : ContDiff ℝ ∞ weight) (hsource : tsupport weight ⊆ (A.param i).source) :
    ContDiff ℝ ∞ (fun x => weight x • (sphericalNormalFiber Γ (A.param i x)).starProjection) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ (A.param i).source
  · exact hWeight.contDiffAt.smul (contDiffAt_infty.mpr
      fun m => A.contDiffAt_sphericalNormalProjection hs hx m)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsource h))
    apply (contDiffAt_const (c := (0 : Vec d →L[ℝ] Vec d))).congr_of_eventuallyEq
    filter_upwards [hz] with y hy
    simp [show weight y = 0 from hy]

end
end Schauder.Analyticity
