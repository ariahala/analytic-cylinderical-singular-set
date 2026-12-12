import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegTrace
import Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy
import Mathlib.MeasureTheory.Function.Holder

/-! # Differentiation of the projected tangent frame -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

open private jacobiFrameDirection chartDerivative_jacobiFrameDirection from
  Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy

/-- Matrix entry of the orthogonal projection onto the link tangent fiber. -/
def tangentFrameEntry (b c : Fin d) (θ : Γ) : ℝ :=
  ((linkTangentFiber Γ θ).starProjection (EuclideanSpace.single c 1)) b

theorem contDiffAt_tangentFrameEntry (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source)
    (m : ℕ) (b c : Fin d) : ContDiffAt ℝ m (fun q => tangentFrameEntry b c (A.param i q)) p := by
  let x := A.param i
  let π : Vec d →L[ℝ] ℝ := EuclideanSpace.proj b
  have h : ContDiffAt ℝ m (fun q => ∑ j, projectedChartCoeff x q j c • linkChartVector x j q) p := by
    apply ContDiffAt.sum
    intro j _
    exact (A.contDiffAt_linkTangentCoeff hp m (EuclideanSpace.single c 1) j).smul (A.contDiffAt_linkChartVector hp m j)
  apply (π.contDiff.contDiffAt.comp p h).congr_of_eventuallyEq
  filter_upwards [x.open_source.mem_nhds hp] with q hq
  exact congrArg π (A.sum_projectedChartCoeff_smul_chartVector_eq_starProjection hq c).symm

/-- Directional derivative in the tangent projection of the ambient coordinate. -/
def tangentFrameEntryDerivative (i : Fin A.count) (a b c : Fin d) (p : Vec l) : ℝ :=
  fderiv ℝ (fun q => tangentFrameEntry b c (A.param i q)) p (jacobiFrameDirection A i p a)

private theorem continuousOn_tangentFrameEntryDerivative (i : Fin A.count) (a b c : Fin d) :
    ContinuousOn (tangentFrameEntryDerivative A i a b c) (A.param i).source := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let x := A.param i
  have hF := ((contDiffAt_tangentFrameEntry A i hp 2 b c).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hdir : ContinuousAt (fun q => jacobiFrameDirection A i q a) p := by
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    apply ContDiffAt.sum
    intro t _
    exact (A.contDiffAt_linkTangentCoeff hp 0 (EuclideanSpace.single a 1) t).smul contDiffAt_const
  exact hF.clm_apply hdir

private theorem tangentFrameEntryDerivative_overlap (i j : Fin A.count)
    (p : (A.param i).source) (q : (A.param j).source) (h : (A.param i) p.val = (A.param j) q.val)
    (a b c : Fin d) : tangentFrameEntryDerivative A i a b c p.val = tangentFrameEntryDerivative A j a b c q.val := by
  let x := A.param i
  let y := A.param j
  let τ (r : Vec l) := y.symm (x r)
  have ht : x p.val ∈ y.target := by
    rw [show x p.val = y q.val from h]
    exact y.map_source q.property
  have hτ : τ p.val = q.val := by
    change y.symm (x p.val) = q.val
    rw [show x p.val = y q.val from h, y.left_inv q.property]
  have hτd : DifferentiableAt ℝ τ p.val :=
    (A.contDiffAt_transition p.property ht 1).differentiableAt (by norm_num)
  have hnear : ∀ᶠ r in 𝓝 p.val, x r ∈ y.target :=
    x.continuousAt p.property (y.open_target.mem_nhds ht)
  have hover : ∀ᶠ r in 𝓝 p.val, y (τ r) = x r :=
    hnear.mono fun _ hr => y.right_inv hr
  have hchain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Γ → F)
      (hf : DifferentiableAt ℝ (fun r : Vec l => f (y r)) q.val) :
      fderiv ℝ (fun r : Vec l => f (x r)) p.val =
        (fderiv ℝ (fun r : Vec l => f (y r)) q.val).comp (fderiv ℝ τ p.val) := by
    have hD : HasFDerivAt (fun r : Vec l => f (y r))
        (fderiv ℝ (fun r : Vec l => f (y r)) q.val) (τ p.val) := by
      rw [hτ]
      exact hf.hasFDerivAt
    exact ((hD.comp p.val hτd.hasFDerivAt).congr_of_eventuallyEq
      (hover.mono fun _ hr => congrArg f hr.symm)).fderiv
  have hchart := hchain (Subtype.val : Γ → Vec d)
    (((A.smooth_param j 1).contDiffAt (y.open_source.mem_nhds q.property)).differentiableAt
      (by norm_num))
  have hdir : fderiv ℝ τ p.val (jacobiFrameDirection A i p.val a) =
      jacobiFrameDirection A j q.val a := by
    apply A.regular_param j q.val q.property
    rw [← ContinuousLinearMap.comp_apply, ← hchart,
      chartDerivative_jacobiFrameDirection A p.property, chartDerivative_jacobiFrameDirection A q.property, h]
  have hf := hchain (tangentFrameEntry b c)
    ((contDiffAt_tangentFrameEntry A j q.property 1 b c).differentiableAt one_ne_zero)
  exact (congrArg (fun L : Vec l →L[ℝ] ℝ => L (jacobiFrameDirection A i p.val a)) hf).trans
    (congrArg (fderiv ℝ (fun r => tangentFrameEntry b c (y r)) q.val) hdir)

private theorem exists_continuous_tangentFrameEntryDerivative (a b c : Fin d) :
    ∃ F : Γ → ℝ, Continuous F ∧ ∀ (i : Fin A.count) (p : (A.param i).source),
      F ((A.param i) p.val) = tangentFrameEntryDerivative A i a b c p.val := by
  let chart (θ : Γ) : Fin A.count := (A.covers θ).choose
  let q (θ : Γ) : (A.param (chart θ)).source :=
    ⟨(A.param (chart θ)).symm θ, (A.param (chart θ)).map_target (A.covers θ).choose_spec⟩
  let F (θ : Γ) := tangentFrameEntryDerivative A (chart θ) a b c (q θ).val
  have hF (i : Fin A.count) (p : (A.param i).source) :
      F ((A.param i) p.val) = tangentFrameEntryDerivative A i a b c p.val := by
    let θ := (A.param i) p.val
    exact tangentFrameEntryDerivative_overlap A (chart θ) i (q θ) p
      ((A.param (chart θ)).right_inv (A.covers θ).choose_spec) a b c
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, hF⟩
  intro θ
  let i := chart θ
  let x := A.param i
  have hi : θ ∈ x.target := (A.covers θ).choose_spec
  let g (η : x.target) : x.source := ⟨x.symm η.val, x.map_target η.property⟩
  have hg : Continuous g :=
    (x.continuousOn_symm.comp_continuous continuous_subtype_val Subtype.property).subtype_mk _
  have hcomp : Continuous fun η : x.target => tangentFrameEntryDerivative A i a b c (g η).val :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_tangentFrameEntryDerivative A i a b c)).comp hg
  have hlocal : ContinuousWithinAt F x.target θ := by
    apply continuousOn_iff_continuous_domRestrict.mpr ?_ θ hi
    have heq : (x.target.domRestrict F) = fun η : x.target => tangentFrameEntryDerivative A i a b c (g η).val := by
      funext η
      change F η.val = _
      rw [← x.right_inv η.property]
      exact hF i (g η)
    rw [heq]
    exact hcomp
  exact hlocal.continuousAt (x.open_target.mem_nhds hi)

/-- On a quadrature cell each derivative coefficient is an essentially bounded
scalar multiplier on the stored angular jet. -/
theorem memLp_tangentFrameEntryDerivative (i : Fin A.count) (a b c : Fin d) :
    MemLp ((A.integrationCell i).indicator (tangentFrameEntryDerivative A i a b c)) ⊤ (volume : Measure (Vec l)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨F,hFc,hF⟩ := exists_continuous_tangentFrameEntryDerivative A a b c
  obtain ⟨C,hC⟩ := (isCompact_univ.image hFc.norm).bddAbove
  have hmeas := ((continuousOn_tangentFrameEntryDerivative A i a b c).mono
    (show A.integrationCell i ⊆ _ from fun _ hp => hp.1)).aestronglyMeasurable (μ := (volume : Measure (Vec l))) (A.measurableSet_integrationCell i)
  apply memLp_top_of_bound ((aestronglyMeasurable_indicator_iff (A.measurableSet_integrationCell i)).2 hmeas) (max 0 C)
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p ∈ A.integrationCell i
  · rw [Set.indicator_of_mem hp,← hF i ⟨p,hp.1⟩]
    exact (hC (Set.mem_image_of_mem _ (Set.mem_univ _))).trans (le_max_right _ _)
  · simp [Set.indicator_of_notMem hp]

def tangentFrameEntryMultiplier (i : Fin A.count) (a b c : Fin d) : Lp ℝ ⊤ (volume : Measure (Vec l)) :=
  (memLp_tangentFrameEntryDerivative A i a b c).toLp _

end
end Schauder.Analyticity
