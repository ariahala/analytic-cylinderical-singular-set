import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceMixed

/-! # The affine terms in the full translation flux on a Sobolev chart cover -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace Topology
noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]

open private exists_linkChartMomentCLM from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceMoment
open private existsUnique_integrationCell from Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

/-- A real Bessel-potential chart array represents the six angular jet slots
on the closed cores on which the link integrals are computed. -/
def RepresentsTranslationJet (D : AnnularChartCover A) (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (u : SimonFluxChartInputs D ι m)
    (Z : Fin D.count → Vec l → SimonAreaFirstJet P n d l) : Prop :=
  ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
    (∀ a, ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)).re : ℂ) =
      chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)) ∧
    chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x = Z i x

private theorem chartBesselRealJet_smul (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (e : ι → P) (u : ι → H^{(m:ℝ)}(Vec l)) (t : ℝ) (x : Vec l) :
    chartBesselRealJet hm (Nat.cast_nonneg m) e (t • u) x = t • chartBesselRealJet hm (Nat.cast_nonneg m) e u x := by
  let ev := (chartBesselPointEvalL hm (Nat.cast_nonneg m) x).restrictScalars ℝ
  have hev a : chartBesselPointEvalL hm (Nat.cast_nonneg m) x ((t • u) a) =
      t • chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u a) := ev.map_smul t (u a)
  simp only [chartBesselRealJet,hev,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Finset.smul_sum,smul_smul]

set_option synthInstance.maxHeartbeats 130000 in
theorem RepresentsTranslationJet.smul {D : AnnularChartCover A} {hm : finrank ℝ (Vec l) < 2*(m:ℝ)}
    {e : ι → SimonAreaFirstJet P n d l} {u : SimonFluxChartInputs D ι m}
    {Z : Fin D.count → Vec l → SimonAreaFirstJet P n d l}
    (h : RepresentsTranslationJet D hm e u Z) (t : ℝ) :
    RepresentsTranslationJet D hm e (t • u) (fun i x => t • Z i x) := by
  intro i x hx
  let ev := (chartBesselPointEvalL hm (Nat.cast_nonneg m) x).restrictScalars ℝ
  have hev a : chartBesselPointEvalL hm (Nat.cast_nonneg m) x ((t • u) i a) =
      t • chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a) := ev.map_smul t (u i a)
  obtain ⟨hr,hz⟩ := h i x hx
  constructor
  · intro a
    rw [hev,← hr a]
    simp
  · change chartBesselRealJet hm _ e ((t • u) i) x = t • Z i x
    rw [← hz]
    exact chartBesselRealJet_smul hm e (u i) t x

private theorem linkMoment_eq_chart_sum (D : AnnularChartCover A) (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (W : (Fin D.count → H^{(m:ℝ)}(Vec l)) →L[ℝ] ℝ)
    (hw : ∀ u, W u = ∫ θ, simonPrecompactAngularFunction D (fun i x =>
      (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i)).re) θ ∂A.riemannianVolume)
    (u : Fin D.count → H^{(m:ℝ)}(Vec l)) (f : Fin D.count → Vec l → ℝ)
    (h : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i)).re = f i x) :
    W u = ∑ i, ∫ x in simonPrecompactAngularCell D i,
      Real.sqrt (linkChartMetric (A.param (D.index i)) x).det * f i x := by
  rw [hw,integral_simonPrecompactAngularFunction]
  · exact Finset.sum_congr rfl fun i _ => setIntegral_congr_fun
      (measurableSet_simonPrecompactAngularCell D i) fun x hx =>
        congrArg (_ * ·) (h i x (simonPrecompactAngularCell_subset_closedBall D i hx))
  · intro i
    exact (Complex.continuous_re.comp (chartBesselContinuousRep hm (Nat.cast_nonneg m) (u i)).continuous).continuousOn

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxSynthPendingDepth 5 in
/-- On one jet ball, the full center flux is the sum of a constant, a bounded
linear functional of the input array, and the intrinsic Taylor moment. -/
theorem exists_translationFlux_affinePart (D : AnnularChartCover A) (v : P → NormalSection Γ)
    (hk : k=l+1) (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (j : Fin (n+1)) (w : Vec d)
    {r : ℝ} (hr : 0 < r) (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m:ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i z, z ∈ ball (0 : SimonAreaFirstJet P n d l) r →
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a) :
    ∃ δ > (0:ℝ), ∃ (c : ℝ) (L : SimonFluxChartInputs D ι m →L[ℝ] ℝ),
      ∀ u Z, ‖u‖ < δ → RepresentsTranslationJet D hm e u Z →
      (∑ i, ∫ x in simonPrecompactAngularCell D i,
        Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) (Z i x)
          (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)) =
        c + L u + simonTranslationTaylorMoment D v hk j w Z := by
  let dir (_ : Fin D.count) (_ : Unit) : SimonAreaFirstJet P n d l :=
    (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)
  obtain ⟨δ,G,hδ,hG⟩ := exists_simonAngularFluxSobolevRealization D v hk m hm e dir
    (fun i => closedBall (D.center i) (D.radius i)) hr F hF hEval
  obtain ⟨W,hw⟩ := exists_linkChartMomentCLM D hm
  let c i := fderiv ℝ (F i) 0 (dir i ())
  let L : SimonFluxChartInputs D ι m →L[ℝ] (Fin D.count → H^{(m:ℝ)}(Vec l)) :=
    ContinuousLinearMap.pi fun i => ((ContinuousLinearMap.proj (R := ℝ) ()).comp
      (chartSobolevCovectorLinearization hm e (fderiv ℝ (F i)) (dir i))).comp (ContinuousLinearMap.proj i)
  refine ⟨δ,hδ,W c,W.comp L,?_⟩
  intro u Z hu hZ
  let rem i := G i (u i) ()
  have hrep (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :=
    (((hG i).2.2.2 (u i) (mem_ball_zero_iff.mpr ((norm_le_pi_norm u i).trans_lt hu)) x hx
      (hZ i x hx).1).2 ())
  have hrem : W rem = simonTranslationTaylorMoment D v hk j w Z := by
    rw [hw,simonTranslationTaylorMoment]
    apply integral_congr_ae
    filter_upwards with θ
    obtain ⟨i,x,hx,he⟩ := (existsUnique_integrationCell (momentCoverAtlas D) θ).exists
    have he' : A.param (D.index i) x = θ := he
    rw [← he',simonPrecompactAngularFunction_param D _ hx,simonPrecompactAngularFunction_param D _ hx]
    have hc := simonPrecompactAngularCell_subset_closedBall D i hx
    exact (hrep i x hc).2.2.trans (by rw [(hZ i x hc).2])
  have hsum := linkMoment_eq_chart_sum D hm W hw (c + L u + rem)
    (fun i x => fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) (Z i x) (dir i ())) (by
      intro i x hx
      obtain ⟨h₀,h₁,h₂⟩ := hrep i x hx
      rw [(hZ i x hx).2] at h₁ h₂
      simp only [Pi.add_apply,map_add,Complex.add_re]
      change (chartBesselPointEvalL hm _ x (c i)).re + (chartBesselPointEvalL hm _ x (L u i)).re +
        (chartBesselPointEvalL hm _ x (rem i)).re = _
      rw [show (chartBesselPointEvalL hm _ x (c i)).re = _ from h₀,
        show (chartBesselPointEvalL hm _ x (L u i)).re = _ from h₁,
        show (chartBesselPointEvalL hm _ x (rem i)).re = _ from h₂]
      simp only [sub_apply]
      abel)
  simpa only [map_add,hrem,ContinuousLinearMap.comp_apply] using hsum.symm

end
end Schauder.Analyticity
