import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet
import Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusMass
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! # Continuous physical representatives at the manuscript Sobolev order -/

namespace Schauder.Analyticity
open Filter MeasureTheory Metric Module Set
open scoped ContDiff Distributions ENNReal SchwartzMap Topology
open private complexChartBump tsupport_complexChartBump complexChartBump_one
  from Schauder.Geometry.Link.Charts.LinkCompactChartCover
open private combineNormalSections exists_sobolev_extension
  from Schauder.Analyticity.Deduction.SpineTraces.SimonSobolevAnalyticAngularJets
noncomputable section
variable {l d s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem schwartz_bound (hm : (finrank ℝ (Vec l):ℝ) < 2*((s:ℝ)-2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : 𝓢(Vec l, ComplexVec d), ∀ j ≤ 2, ∀ x,
      ‖iteratedFDeriv ℝ j z x‖ ≤ B * ‖SchwartzMap.toBesselPotentialSpaceCLM (s:ℝ) 2 z‖ := by
  obtain ⟨B,hB,h⟩ := TemperedDistribution.exists_norm_iteratedFDeriv_le_mul_norm_toBesselPotentialSpace
    (E := Vec l) (F := ComplexVec d) (k := 2) hm
  refine ⟨B,hB,fun z j hj x => ?_⟩
  let Z := SchwartzMap.toBesselPotentialSpaceCLM (s:ℝ) 2 z
  have he : ((z.toLp 2 : Lp (ComplexVec d) 2 (volume : Measure (Vec l))) : 𝓢'(Vec l, ComplexVec d)) =
      Z.toDistr := by rw [Lp.toTemperedDistribution_toLp_eq, SchwartzMap.toDistr_toBesselPotentialSpaceCLM]
  have hm := he.symm ▸ Z.memSobolev_toDistr
  have hZ : hm.toBesselPotentialSpace = Z := BesselPotentialSpace.ext
    (hm.toBesselPotentialSpace_toDistr.trans he)
  simpa only [hZ] using h hm z.continuous (z.coeFn_toLp 2 volume) j hj x

theorem exists_weakTranslation_chartJetBound (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hm : (finrank ℝ (Vec l):ℝ) < 2*((s:ℝ)-2)) (i : Fin A.count)
    (x : Vec l) (r : ℝ) (hr : 0 < r) (hsrc : closedBall x (2*r) ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothNormalSection A, ∀ p ∈ closedBall x r,
      ∀ j ≤ 2, ‖iteratedFDeriv ℝ j (fun y => (u.val (A.param i y)).val) p‖ ≤
        C * ‖smoothLinkSobolev A hsphere s u‖ := by
  let b : ContDiffBump x := ⟨3*r/2,2*r,by positivity,by linarith only [hr]⟩
  let ψ := complexChartBump b
  have hψ : tsupport ψ = closedBall x (2*r) := tsupport_complexChartBump b
  have hcomp : HasCompactSupport ψ := by change IsCompact (tsupport ψ); rw [hψ]; exact isCompact_closedBall _ _
  obtain ⟨B,hB,hEucl⟩ := schwartz_bound (d := d) hm
  obtain ⟨C,hC,hcut⟩ := A.exists_norm_sobolev_normalSection_chart_cutoff_le hsphere
    i s (isCompact_closedBall x (2*r)) hsrc ψ hψ.subset
  refine ⟨B*C,mul_nonneg hB hC,?_⟩
  intro u p hp j hj
  obtain ⟨z,hz⟩ := A.exists_schwartz_normalSection_chart_cutoff i u ψ hcomp (hψ.subset.trans hsrc)
  let f (w : Vec l) := (u.val (A.param i w)).val
  have hf : ContDiffAt ℝ j f p := (u.property i j).contDiffAt
    ((A.param i).open_source.mem_nhds (hsrc (closedBall_subset_closedBall (by linarith only [hr]) hp)))
  have hnear : (⇑z : Vec l → ComplexVec d) =ᶠ[𝓝 p] euclideanOfRealLinearIsometry d ∘ f := by
    have hmem : p ∈ ball x (3*r/2) := closedBall_subset_ball (by linarith only [hr]) hp
    filter_upwards [isOpen_ball.mem_nhds hmem] with y hy
    rw [hz y, show ψ y = 1 from complexChartBump_one b (ball_subset_closedBall hy), one_smul]
    rfl
  have habs := hcut u (smoothLinkSobolev A hsphere s u).val (ae_smoothLinkSobolev A hsphere u) z hz
  change ‖iteratedFDeriv ℝ j f p‖ ≤ _
  rw [← (euclideanOfRealLinearIsometry d).norm_iteratedFDeriv_comp_left hf le_rfl,
    ← (hnear.iteratedFDeriv ℝ j).eq_of_nhds]
  exact (hEucl z j hj p).trans ((mul_le_mul_of_nonneg_left habs hB).trans_eq (mul_assoc _ _ _).symm)

private def sectionMap (u : SmoothNormalSection A) : C(Γ,Vec d) :=
  letI := A.chartedSpace
  ⟨fun θ => (u.val θ).val, (SmoothNormalSection.contMDiff_ambient A u).continuous⟩

private theorem exists_fieldRep [CompactSpace Γ] (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (hm : (finrank ℝ (Vec l):ℝ) < 2*((s:ℝ)-2)) :
    ∃ F : LinkSobolev A s →L[ℝ] C(Γ,Vec d), ∀ u, F (smoothLinkSobolev A hs s u) = sectionMap u := by
  let D := annularChartCover A
  choose C hC hB using fun i => exists_weakTranslation_chartJetBound hs hm (D.index i)
    (D.center i) (D.radius i) (D.good i).1 (D.good i).2
  have hbd (u : SmoothNormalSection A) : ‖sectionMap u‖ ≤ (∑ i, C i) * ‖smoothLinkSobolev A hs s u‖ := by
    apply (ContinuousMap.norm_le _ (mul_nonneg (Finset.sum_nonneg (fun i _ => hC i)) (norm_nonneg _))).2
    intro θ
    obtain ⟨i,x,hx,rfl⟩ := D.covers θ
    have hb := hB i u x (ball_subset_closedBall hx) 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j)
      (Finset.mem_univ i)) (norm_nonneg _))
  exact exists_sobolev_extension hs s sectionMap hbd (fun a b u v => by ext θ : 1; rfl)

/-- The actual continuous ambient high height represented by an angular Sobolev section. -/
def weakTranslationFieldRep [CompactSpace Γ] (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (hm : (finrank ℝ (Vec l):ℝ) < 2*((s:ℝ)-2)) : LinkSobolev A s →L[ℝ] C(Γ,Vec d) :=
  (exists_fieldRep (A := A) hs hm).choose

theorem weakTranslationFieldRep_smooth [CompactSpace Γ] (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (hm : (finrank ℝ (Vec l):ℝ) < 2*((s:ℝ)-2)) (u : SmoothNormalSection A) (θ : Γ) :
    weakTranslationFieldRep hs hm (smoothLinkSobolev A hs s u) θ = (u.val θ).val := by
  exact congrArg (fun f : C(Γ,Vec d) => f θ) ((exists_fieldRep hs hm).choose_spec u)

/-- The continuous representative gives the original order-zero jet in the
atlas Hilbert space, so its angular values represent the given Sobolev class. -/
theorem linkContinuousJetL_weakTranslationFieldRep [CompactSpace Γ] (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (hm : (finrank ℝ (Vec l):ℝ) < 2*((s:ℝ)-2)) (z : LinkSobolev A s) :
    linkContinuousJetL A (weakTranslationFieldRep hs hm z) = (lowerLinkSobolevCLM A (Nat.zero_le s) z).val := by
  refine (denseRange_smoothLinkSobolev A hs s).induction_on z
    (p := fun w => linkContinuousJetL A (weakTranslationFieldRep hs hm w) =
      (lowerLinkSobolevCLM A (Nat.zero_le s) w).val)
    (isClosed_eq ((linkContinuousJetL A).continuous.comp (weakTranslationFieldRep hs hm).continuous)
      (continuous_subtype_val.comp (lowerLinkSobolevCLM A (Nat.zero_le s)).continuous)) ?_
  intro u
  rw [lowerLinkSobolevCLM_smoothLinkSobolev]
  exact linkContinuousJetL_eq_smoothLinkSobolev A hs u _ (weakTranslationFieldRep_smooth hs hm u)

end
end Schauder.Analyticity
