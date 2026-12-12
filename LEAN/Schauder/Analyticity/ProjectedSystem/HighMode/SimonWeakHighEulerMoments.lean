import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceCover
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationFullFlux

/-! # Tested moments of the full area covector on Sobolev chart jets -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace Topology

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {ι : Type*} [Fintype ι]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2200000

private theorem eval_full_covector {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ev : Y →L[ℝ] ℝ) (c t r : Y)
    (J K L : E →L[ℝ] ℝ) (w : E) (hc : ev c = K w) (ht : ev t = L w)
    (hr : ev r = (J-K-L) w) : ev (c+t+r) = J w := by
  rw [map_add,map_add,hc,ht,hr]
  simp only [sub_apply]
  abel

/-- The full covector paired with any continuous chart test has an analytic
moment on one common ball of Sobolev jets, independently of the test. -/
theorem HasSimonGaugeModelGeometry.exists_analytic_testedAreaMoment
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) (ξ : ι → 𝒥) :
    ∃ δ > (0:ℝ), ∀ (w : Fin D.count → Vec l → 𝒥),
      (∀ i, ContinuousOn (w i) (closedBall (D.center i) (D.radius i))) →
      ∃ M : SimonFluxChartInputs D ι m → ℝ, AnalyticOnNhd ℝ M (ball 0 δ) ∧
        ∀ u Z, ‖u‖ < δ → RepresentsTranslationJet D hm ξ u Z →
          M u = ∑ i, ∫ x in simonPrecompactAngularCell D i,
            Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
            fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) (Z i x) (w i x) := by
  classical
  let _ : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  let B := finBasis ℝ 𝒥
  let I := Fin (finrank ℝ 𝒥)
  let X := SimonFluxChartInputs D ι m
  let Y := H^{(m:ℝ)}(Vec l)
  let core i := closedBall (D.center i) (D.radius i)
  obtain ⟨r,F,hr,hF,hEval⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hmin hint m hm
  obtain ⟨δ,G,hδ,hG⟩ := exists_simonAngularFluxSobolevRealization D v hk m hm ξ
    (fun _ (a : I) => B a) core hr F hF hEval
  let L i := chartSobolevCovectorLinearization hm ξ (fderiv ℝ (F i)) (fun a : I => B a)
  let V (a : I) (i : Fin D.count) (u : ι → Y) := fderiv ℝ (F i) 0 (B a) + L i u a + G i u a
  have hV (a : I) (i : Fin D.count) (u : ι → Y) (hu : ‖u‖ < δ) : AnalyticAt ℝ (V a i) u := by
    let π : (I → Y) →L[ℝ] Y := ContinuousLinearMap.proj a
    exact (analyticAt_const.add ((π.comp (L i)).analyticAt u)).add
      ((π.analyticAt _).comp ((hG i).1 u (mem_ball_zero_iff.mpr hu)))
  refine ⟨δ,hδ,?_⟩
  intro w hw
  let density (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  let μ (i : Fin D.count) := volume.restrict (simonPrecompactAngularCell D i)
  let weight (a : I) (i : Fin D.count) (x : Vec l) := density i x * B.coord a (w i x)
  have hwc (a : I) (i : Fin D.count) : ContinuousOn (weight a i) (core i) :=
    ((A.continuousOn_chartDensity (D.index i)).mono (closedBall_subset_simonAngularSource D i)).mul
      ((B.coord a).continuous_of_finiteDimensional.comp_continuousOn (hw i))
  have hwi (a : I) (i : Fin D.count) : Integrable (weight a i) (μ i) :=
    ((hwc a i).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (simonPrecompactAngularCell_subset_closedBall D i)
  let W := finiteCoverSobolevMomentL hm (Nat.cast_nonneg m) μ weight hwi
  let M (u : X) := ∑ a : I, W (finiteCoverChartMap (V a) u) a
  refine ⟨M,?_,?_⟩
  · intro u hu
    apply Finset.analyticAt_fun_sum
    intro a _
    let π : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj a
    exact ((π.comp W).analyticAt _).comp (analyticAt_finiteCoverChartMap (V a) u
      (fun i => hV a i _ ((norm_le_pi_norm u i).trans_lt (mem_ball_zero_iff.mp hu))))
  intro u Z hu hZ
  let g (a : I) (i : Fin D.count) (x : Vec l) := (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (V a i (u i))).re
  have hvv (a : I) (i : Fin D.count) (x : Vec l) (hx : x ∈ core i) :
      g a i x = fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) (Z i x) (B a) := by
    have h := ((hG i).2.2.2 (u i) (mem_ball_zero_iff.mpr ((norm_le_pi_norm u i).trans_lt hu))
      x hx (hZ i x hx).1).2 a
    let ev := Complex.reCLM.comp ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x).restrictScalars ℝ)
    let z := chartBesselRealJet hm (Nat.cast_nonneg m) ξ (u i) x
    let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk (D.index i) x)
    exact (eval_full_covector ev _ _ _ (J z) (J 0) (fderiv ℝ J 0 z) (B a) h.1 h.2.1 h.2.2).trans
      (congrArg (fun y => J y (B a)) (hZ i x hx).2)
  have hInt (a : I) (i : Fin D.count) : IntegrableOn (fun x => weight a i x * g a i x)
      (simonPrecompactAngularCell D i) :=
    (((hwc a i).mul ((Complex.continuous_re.comp
      (chartBesselContinuousRep hm (Nat.cast_nonneg m) (V a i (u i))).continuous).continuousOn)
      ).integrableOn_compact (isCompact_closedBall _ _)).mono_set (simonPrecompactAngularCell_subset_closedBall D i)
  have hM (a : I) : W (finiteCoverChartMap (V a) u) a = ∑ i, ∫ x in simonPrecompactAngularCell D i,
      weight a i x * g a i x :=
    finiteCoverSobolevMomentL_eq_sum_integral hm _ μ weight hwi _ _ (fun _ => Eventually.of_forall fun _ => rfl) a
  unfold M
  simp only [hM]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_finsetSum _ (fun a _ => hInt a i)]
  apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
  intro x hx
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) (Z i x)
  change ∑ a : I, (density i x * B.coord a (w i x)) * g a i x = density i x * J (w i x)
  simp only [hvv _ i x (simonPrecompactAngularCell_subset_closedBall D i hx),mul_assoc,← Finset.mul_sum]
  congr 1
  simpa only [map_sum,map_smul,smul_eq_mul,Basis.coord_apply] using congrArg J (B.sum_repr (w i x))

end
end Schauder.Analyticity
