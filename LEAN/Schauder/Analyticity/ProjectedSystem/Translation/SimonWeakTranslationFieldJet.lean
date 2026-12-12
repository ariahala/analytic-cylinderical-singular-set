import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationEmbedding

/-! # Chart derivatives of the Sobolev height representative -/
namespace Schauder.Analyticity
open Filter Metric Module Set
open scoped ContDiff Topology
open private combineNormalSections exists_sobolev_extension
  from Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets
noncomputable section

variable {l d s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 140000
set_option maxSynthPendingDepth 5
set_option maxHeartbeats 1600000

/-- In each angular chart, differentiation of the continuous representative at
a point is bounded linear on the original Sobolev space. -/
theorem exists_weakTranslationFieldFDeriv (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (hm : (finrank ℝ (Vec l):ℝ) < 2*((s:ℝ)-2))
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    ∃ L : LinkSobolev A s →L[ℝ] (Vec l →L[ℝ] Vec d), ∀ z : LinkSobolev A s,
      HasFDerivAt (fun y => weakTranslationFieldRep hs hm z (A.param i y)) (L z) x := by
  classical
  obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp (A.param i).open_source x hx
  let r := ρ/3
  have hr : 0 < r := by dsimp [r]; positivity
  have hregion : closedBall x (2*r) ⊆ (A.param i).source :=
    (closedBall_subset_ball (show 2*r < ρ by dsimp [r]; linarith)).trans hsub
  obtain ⟨C,hC,hB⟩ := exists_weakTranslation_chartJetBound hs hm i x r hr hregion
  let f (u : SmoothNormalSection A) (y : Vec l) := (u.val (A.param i y)).val
  have hf (u : SmoothNormalSection A) {y : Vec l} (hy : y ∈ ball x r) : DifferentiableAt ℝ (f u) y :=
    ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds
      (hregion ((closedBall_subset_closedBall (by linarith : r ≤ 2*r)) (ball_subset_closedBall hy))))).differentiableAt
      (by decide)
  have hdata (y : Vec l) (hy : y ∈ ball x r) :
      ∃ D : LinkSobolev A s →L[ℝ] (Vec l →L[ℝ] Vec d), ∀ u : SmoothNormalSection A,
        D (smoothLinkSobolev A hs s u) = fderiv ℝ (f u) y := by
    apply exists_sobolev_extension hs s (fun u => fderiv ℝ (f u) y) (B := C)
    · intro u
      have h := hB u y (ball_subset_closedBall hy) 1 (by decide)
      simpa only [norm_iteratedFDeriv_one] using h
    · intro a b u v
      have he : f (combineNormalSections a b u v) = a • f u + b • f v := rfl
      rw [he,fderiv_add ((hf u hy).const_smul a) ((hf v hy).const_smul b),
        fderiv_const_smul_field,fderiv_const_smul_field]
      rfl
  choose D hD using hdata
  let L (y : Vec l) : LinkSobolev A s →L[ℝ] (Vec l →L[ℝ] Vec d) := if hy : y ∈ ball x r then D y hy else 0
  have hd (u : SmoothNormalSection A) (y : Vec l) (hy : y ∈ ball x r) :
      L y (smoothLinkSobolev A hs s u) = fderiv ℝ (f u) y := by simpa only [L,dite_eq_left hy] using hD y hy u
  have hbd (y : Vec l) (hy : y ∈ ball x r) (z : LinkSobolev A s) : ‖L y z‖ ≤ C*‖z‖ := by
    refine (denseRange_smoothLinkSobolev A hs s).induction_on z
      (p := fun z => ‖L y z‖ ≤ C*‖z‖) (isClosed_le (L y).continuous.norm (continuous_const.mul continuous_norm)) ?_
    intro u
    rw [hd u y hy]
    simpa only [norm_iteratedFDeriv_one] using hB u y (ball_subset_closedBall hy) 1 (by decide)
  refine ⟨L x,?_⟩
  intro z
  obtain ⟨a,ha,hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_smoothLinkSobolev A hs s z)
  choose u hu using ha
  have ht : Tendsto (fun n => smoothLinkSobolev A hs s (u n)) atTop (𝓝 z) := by simpa only [hu] using hlim
  have hdist : Tendsto (fun n => C*‖smoothLinkSobolev A hs s (u n) - z‖) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul (ht.sub_const z).norm : Tendsto _ _ (𝓝 (C*‖z-z‖)))
  apply hasFDerivAt_of_tendstoUniformlyOn (l := atTop) isOpen_ball
    (f := fun n => f (u n)) (f' := fun n y => L y (smoothLinkSobolev A hs s (u n)))
    (g' := fun y => L y z) _ _ _ (mem_ball_self hr)
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hdist.eventually (gt_mem_nhds hε)] with n hn y hy
    rw [dist_comm,dist_eq_norm,← map_sub]
    exact (hbd y hy _).trans_lt hn
  · intro n y hy
    rw [hd (u n) y hy]
    exact (hf (u n) hy).hasFDerivAt
  · intro y _
    let E := (ContinuousMap.evalCLM ℝ (A.param i y) : C(Γ,Vec d) →L[ℝ] Vec d).comp
      (weakTranslationFieldRep (A := A) hs hm)
    simpa only [Function.comp_def,E,ContinuousLinearMap.comp_apply,ContinuousMap.evalCLM_apply,weakTranslationFieldRep_smooth,f] using
      (E.continuous.continuousAt.tendsto.comp ht)

end
end Schauder.Analyticity
