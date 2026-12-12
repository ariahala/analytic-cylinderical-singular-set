import Schauder.Analyticity.ProjectedSystem.HighMode.SimonSobolevNormalChartJets
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonInnerChartAreaCutoffs
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

/-! # The fixed chart weights in the physical angular flux -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped BesselPotentialSpace ContDiff SchwartzMap Topology

open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients
open private chartBesselPointEvalL_toSchwartz from Schauder.Analyticity.ProjectedSystem.HighMode.SimonSobolevChartJetCoordinates

noncomputable section

variable {l d m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A smaller finite cover lets the exact area formula on an open coordinate ball
be used on the whole closed core of each new chart. -/
theorem AnnularChartCover.exists_inner_closedChartCore_subset (C : AnnularChartCover A) :
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count),
      (∀ i, D.index i = C.index (parent i)) ∧
      ∀ i, closedBall (D.center i) (D.radius i) ⊆ ball (C.center (parent i)) (C.radius (parent i)) := by
  obtain ⟨D,parent,hIndex,hNested⟩ := C.exists_inner_horizontal_cover 0
  refine ⟨D,parent,hIndex,?_⟩
  intro i x hx
  have h : ((1 : ℝ),x,(0 : Vec 0)) ∈ unitAnnulusClosedChartCore D i (1/2) 2 1 := by
    exact ⟨by constructor <;> norm_num, hx, mem_closedBall_self zero_le_one⟩
  exact (hNested i h).2.1

private theorem exists_chartWeightMultiplier (D : AnnularChartCover A) (i : Fin D.count)
    (hm : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (m : ℝ))
    (g : Vec l → ℝ) (hg : ContDiffOn ℝ ∞ g (A.param (D.index i)).source) :
    ∃ T : H^{(m : ℝ)}(Vec l) →L[ℝ] H^{(m : ℝ)}(Vec l),
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ u,
        chartBesselPointEvalL hm (Nat.cast_nonneg m) x (T u) =
          (g x : ℂ) * chartBesselPointEvalL hm (Nat.cast_nonneg m) x u := by
  obtain ⟨_,χ,_,_,hχ⟩ := D.exists_holderApproximationCover
  have hsupp : tsupport (χ i) ⊆ (A.param (D.index i)).source :=
    (hχ i).2.2.2.2.2.trans (ball_subset_closedBall.trans (D.good i).2)
  have hsm : ContDiff ℝ ∞ (fun x => χ i x * g x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ (A.param (D.index i)).source
    · exact (hχ i).1.contDiffAt.mul (hg.contDiffAt ((A.param (D.index i)).open_source.mem_nhds hx))
    · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hsupp h))
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      simp [show χ i y = 0 from hy]
  have hc : HasCompactSupport (fun x => χ i x * g x) :=
    (hχ i).2.2.2.2.1.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
  let ψ : 𝓢(Vec l, ℂ) := (hc.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hsm)
  let W := SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 ψ
  refine ⟨(BesselPotentialSpace.mulCLM hm W).restrictScalars ℝ, fun x hx u => ?_⟩
  change chartBesselPointEvalL hm (Nat.cast_nonneg m) x (BesselPotentialSpace.mulCLM hm W u) = _
  rw [chartBesselPointEvalL_mulCLM, chartBesselPointEvalL_toSchwartz]
  change ((χ i x * g x : ℝ) : ℂ) * _ = _
  rw [(hχ i).2.2.1 hx, one_mul]

/-- Multiplication by the chart volume density and projection onto the normal fiber
is a fixed bounded operator on the whole finite array of angular flux components.
Its real coordinate formula holds up to the boundary of each chart core. -/
theorem AnnularChartCover.exists_angularFluxWeightCLM (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hm : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (m : ℝ)) :
    let E := Fin D.count → (Fin l × Fin d) → H^{(m : ℝ)}(Vec l)
    ∃ W : E →L[ℝ] E, ∀ u i a b x, x ∈ closedBall (D.center i) (D.radius i) →
      (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (W u i (a,b))).re =
        ∑ c, (Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
          ((sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection (EuclideanSpace.single b 1)) c) *
          (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i (a,c))).re := by
  intro E
  let g (i : Fin D.count) (b c : Fin d) (x : Vec l) : ℝ :=
    Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
      ((sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection (EuclideanSpace.single b 1)) c
  have hg (i : Fin D.count) (b c : Fin d) :
      ContDiffOn ℝ ∞ (g i b c) (A.param (D.index i)).source := by
    apply (contDiffOn_chartDensity A (D.index i)).mul
    apply contDiffOn_infty.mpr
    intro k x hx
    exact ((EuclideanSpace.proj c : Vec d →L[ℝ] ℝ).contDiff.contDiffAt.comp x
      ((A.contDiffAt_sphericalNormalProjection hsphere hx k).clm_apply
        (contDiffAt_const (c := EuclideanSpace.single b 1)))).contDiffWithinAt
  choose T hT using fun i b c => exists_chartWeightMultiplier D i hm (g i b c) (hg i b c)
  let slot (i : Fin D.count) (z : Fin l × Fin d) : E →L[ℝ] H^{(m : ℝ)}(Vec l) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin l × Fin d => H^{(m : ℝ)}(Vec l)) z).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin D.count => (Fin l × Fin d) → H^{(m : ℝ)}(Vec l)) i)
  let W : E →L[ℝ] E := ContinuousLinearMap.pi fun i => ContinuousLinearMap.pi fun z =>
    ∑ c : Fin d, (T i z.2 c).comp (slot i (z.1,c))
  refine ⟨W, fun u i a b x hx => ?_⟩
  change (chartBesselPointEvalL hm (Nat.cast_nonneg m) x
    ((∑ c : Fin d, (T i b c).comp (slot i (a,c))) u)).re = _
  rw [sum_apply, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro c _
  change (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (T i b c (u i (a,c)))).re = _
  rw [hT i b c x hx]
  simp [Complex.mul_re, g]

end

end Schauder.Analyticity
