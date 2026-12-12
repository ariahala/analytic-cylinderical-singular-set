import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRemainder

/-! # Analytic chart lifts of the signed high Taylor remainder -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}


open private realPart_density_mul from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighHeightValueEstimate
open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients
open private exists_chartWeightMultiplier from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxWeights

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option maxRecDepth 1800
set_option cleanup.letToHave false

private theorem exists_analyticHighHeightRemainder
    {ι : Type*} [Fintype ι] {m : ℕ} (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (hm : finrank ℝ (Vec l) < 2 * (m : ℝ))
    (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
    {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball (0 : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ w : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z w)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z w) :
    ∃ (V : SimonFluxChartInputs D ι m → Fin D.count → Fin d → H^{(m : ℝ)}(Vec l))
      (t : ℝ), 0 < t ∧ AnalyticAt ℝ V 0 ∧ V 0 = 0 ∧ fderiv ℝ V 0 = 0 ∧
      ∀ u, ‖u‖ < t → ∀ i c x, x ∈ closedBall (D.center i) (D.radius i) →
        (∀ a, ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)) →
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (V u i c)).re =
          simonHighHeightValueRemainder v hk (D.index i) x
            (chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x) (EuclideanSpace.single c 1) := by
  classical
  let w (_ : Fin D.count) (c : Fin d) : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l :=
    simonAreaDividedHeightSlot (EuclideanSpace.single c 1)
  obtain ⟨t, G, ht, hG⟩ := exists_simonAngularFluxSobolevRealization D v hk m hm e w
    (fun i => closedBall (D.center i) (D.radius i)) hr F hF hEval
  let H := H^{(m : ℝ)}(Vec l)
  let μ (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  choose W hW using fun i => exists_chartWeightMultiplier D i hm (μ i) (contDiffOn_chartDensity A (D.index i))
  let M (i : Fin D.count) : (Fin d → H) →L[ℝ] (Fin d → H) :=
    ContinuousLinearMap.pi fun c => (W i).comp (ContinuousLinearMap.proj c)
  let Q (i : Fin D.count) (u : ι → H) : Fin d → H := M i (G i u)
  have hQ (i : Fin D.count) : AnalyticAt ℝ (Q i) 0 :=
    ((M i).analyticAt _).comp ((hG i).1 0 (mem_ball_self ht))
  have hQ₀ (i : Fin D.count) : Q i 0 = 0 := by
    change M i (G i 0) = 0
    rw [(hG i).2.1, map_zero]
  have hQ₁ (i : Fin D.count) : fderiv ℝ (Q i) 0 = 0 := by
    have h := (M i).hasFDerivAt.comp 0 ((hG i).1 0 (mem_ball_self ht)).differentiableAt.hasFDerivAt
    change fderiv ℝ (M i ∘ G i) 0 = 0
    rw [h.fderiv, (hG i).2.2.1, ContinuousLinearMap.comp_zero]
  obtain ⟨hz,hd⟩ := finiteCoverChartMap_zero_and_fderiv_zero Q
    (fun i => (hQ i).differentiableAt) hQ₀ hQ₁
  refine ⟨finiteCoverChartMap Q,t,ht,analyticAt_finiteCoverChartMap Q 0 hQ,hz,hd,?_⟩
  · intro u hu i c x hx hReal
    have hu' := (norm_le_pi_norm u i).trans_lt hu
    have he := ((hG i).2.2.2 (u i) (mem_ball_zero_iff.mpr hu') x hx hReal).2 c |>.2.2
    change (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (W i (G i (u i) c))).re = _
    exact (congrArg Complex.re (hW i x hx (G i (u i) c))).trans
      ((realPart_density_mul _ _).trans (congrArg (μ i x * ·) he))

private theorem exists_analyticAngularRemainder {ι : Type*} [Fintype ι] (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (m : ℕ) (hm : finrank ℝ (Vec l) < 2 * (m : ℝ))
    (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ j ∈ ball (0 : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ z : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) j z)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) j z) :
    ∃ (V : SimonFluxChartInputs D ι m → SimonFluxChartOutputs D m) (t : ℝ),
      0 < t ∧ AnalyticAt ℝ V 0 ∧ V 0 = 0 ∧ fderiv ℝ V 0 = 0 ∧
      ∀ u, ‖u‖ < t → ∀ i a b x, x ∈ closedBall (D.center i) (D.radius i) →
        (∀ z, ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i z)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i z)) →
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (V u i (a,b))).re =
          simonHighAngularFluxRemainder v hk (D.index i) x
            (chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x) a b := by
  let J := SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l
  let X := SimonFluxChartInputs D ι m
  let Y := SimonFluxChartOutputs D m
  let w (_ : Fin D.count) (z : Fin l × Fin d) : J := simonAngularFluxDirection z.1 z.2
  obtain ⟨δ,G,hδ,hG⟩ := exists_simonAngularFluxSobolevRealization D v hk m hm e w
    (fun i => closedBall (D.center i) (D.radius i)) hr F hF hEval

  obtain ⟨W,hW⟩ := D.exists_angularFluxWeightCLM hsphere hm
  let g : X → Y := finiteCoverChartMap G
  have ha : AnalyticAt ℝ g 0 := analyticAt_finiteCoverChartMap G 0 (fun i => (hG i).1 0 (mem_ball_self hδ))
  obtain ⟨hz,hd⟩ := finiteCoverChartMap_zero_and_fderiv_zero G
    (fun i => ((hG i).1 0 (mem_ball_self hδ)).differentiableAt)
    (fun i => (hG i).2.1) (fun i => (hG i).2.2.1)
  refine ⟨W ∘ g,δ,hδ,(W.analyticAt _).comp ha,(congrArg W hz).trans (map_zero W),?_,?_⟩
  · rw [(W.hasFDerivAt.comp 0 ha.differentiableAt.hasFDerivAt).fderiv]
    change W.comp (fderiv ℝ (finiteCoverChartMap G) 0) = 0
    rw [hd,ContinuousLinearMap.comp_zero]
  · intro u hu i a b x hx hreal
    have he := ((hG i).2.2.2 (u i) (mem_ball_zero_iff.mpr ((norm_le_pi_norm u i).trans_lt hu)) x hx hreal).2
    change (chartBesselPointEvalL hm _ x (W (g u) i (a,b))).re = _
    rw [hW (g u) i a b x hx,simonHighAngularFluxRemainder,simonAngularFluxComponent_eq_sum]
    apply Finset.sum_congr rfl
    intro c _
    exact congrArg (simonAngularFluxWeight A (D.index i) x b c * ·) (he (a,c)).2.2

end
end Schauder.Analyticity
