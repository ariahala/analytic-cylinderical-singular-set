import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxOnCover
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonFiniteCoverWeightedMoments
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume

/-! # Translation-current Taylor moments on a finite link cover -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal Topology

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]

/-- The nonlinear part of the intrinsic translation current tested in the
base direction `j` and the ambient direction `w`. The integral is taken
against the reference link volume. -/
def simonTranslationTaylorMoment (D : AnnularChartCover A) (v : P → NormalSection Γ)
    (hk : k = l+1) (j : Fin (n+1)) (w : Vec d)
    (z : Fin D.count → Vec l → SimonAreaFirstJet P n d l) : ℝ :=
  ∫ θ, simonPrecompactAngularFunction D (fun i x =>
    let J := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)
    (J (z i x) - J 0 - fderiv ℝ J 0 (z i x))
      (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)) θ ∂A.riemannianVolume

open private existsUnique_integrationCell from Schauder.Analyticity.Foundations.ModelCone.LinkHausdorffArea
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

private theorem exists_linkChartMomentCLM (D : AnnularChartCover A)
    (hm : finrank ℝ (Vec l) < 2 * (m : ℝ)) :
    ∃ W : (Fin D.count → H^{(m : ℝ)}(Vec l)) →L[ℝ] ℝ, ∀ u,
      W u = ∫ θ, simonPrecompactAngularFunction D (fun i x =>
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i)).re) θ ∂A.riemannianVolume := by
  let μ (i : Fin D.count) := volume.restrict (simonPrecompactAngularCell D i)
  let weight (_ : Unit) (i : Fin D.count) (x : Vec l) :=
    Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  have hw (a : Unit) (i : Fin D.count) : Integrable (weight a i) (μ i) :=
    (((A.continuousOn_chartDensity (D.index i)).mono (closedBall_subset_simonAngularSource D i)
      ).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        (simonPrecompactAngularCell_subset_closedBall D i)
  let W := (ContinuousLinearMap.proj (R := ℝ) ()).comp
    (finiteCoverSobolevMomentL hm (Nat.cast_nonneg m) μ weight hw)
  refine ⟨W,fun u => ?_⟩
  let g (i : Fin D.count) (x : Vec l) := (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i)).re
  have hg (i : Fin D.count) : Continuous (g i) :=
    Complex.continuous_re.comp (chartBesselContinuousRep hm (Nat.cast_nonneg m) (u i)).continuous
  exact (finiteCoverSobolevMomentL_eq_sum_integral hm (Nat.cast_nonneg m) μ weight hw u g
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) ()).trans
      (integral_simonPrecompactAngularFunction D g (fun i => (hg i).continuousOn)).symm

open private fluxHolder_comp from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxOnCover

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1400000 in
/-- The analytic Gram area lift on closed chart cores gives the actual
integrated center-slot remainder. Its cylinder Hölder norm is quadratic,
and its difference gains one factor of the common input size. -/
theorem exists_simonTranslationTaylorMoment_estimate (D : AnnularChartCover A)
    (v : P → NormalSection Γ) (hk : k = l + 1)
    (hm : finrank ℝ (Vec l) < 2 * (m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (j : Fin (n+1)) (w : Vec d)
    {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball (0 : SimonAreaFirstJet P n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a) :
    ∃ M : SimonFluxChartInputs D ι m → ℝ, ∃ K ≥ 0, ∃ δ > 0,
      AnalyticAt ℝ M 0 ∧ M 0 = 0 ∧ fderiv ℝ M 0 = 0 ∧
      (∀ u, ‖u‖ < δ →
        (∀ i x, x ∈ closedBall (D.center i) (D.radius i) → ∀ a,
          ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)).re : ℂ) =
            chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)) →
        M u = simonTranslationTaylorMoment D v hk j w
          (fun i x => chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x)) ∧
      ∀ {N : ℕ} (α : ℝ≥0) (R B Δ : ℝ) (u z : Point N → SimonFluxChartInputs D ι m),
        0 ≤ B → B < δ → 0 ≤ Δ →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R z ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => u p - z p) ≤ ENNReal.ofReal Δ →
        cylHolder α R (fun p => M (u p)) ≤ ENNReal.ofReal (K * B^2) ∧
        cylHolder α R (fun p => M (u p) - M (z p)) ≤ ENNReal.ofReal (K * B * Δ) := by
  let dir (_ : Fin D.count) (_ : Unit) : SimonAreaFirstJet P n d l :=
    (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)
  obtain ⟨ρ,G,hρ,hG⟩ := exists_simonAngularFluxSobolevRealization
    D v hk m hm e dir (fun i => closedBall (D.center i) (D.radius i)) hr F hF hEval
  let g (i : Fin D.count) (u : ι → H^{(m : ℝ)}(Vec l)) := G i u ()
  let π : (Unit → H^{(m : ℝ)}(Vec l)) →L[ℝ] H^{(m : ℝ)}(Vec l) := ContinuousLinearMap.proj ()
  have hg (i : Fin D.count) : AnalyticAt ℝ (g i) 0 :=
    (π.analyticAt (G i 0)).comp ((hG i).1 0 (mem_ball_self hρ))
  have hz (i : Fin D.count) : g i 0 = 0 := congrFun (hG i).2.1 ()
  have hd (i : Fin D.count) : fderiv ℝ (g i) 0 = 0 := by
    change fderiv ℝ (π ∘ G i) 0 = 0
    rw [fderiv_comp _ π.differentiableAt ((hG i).1 0 (mem_ball_self hρ)).differentiableAt,
      π.fderiv, (hG i).2.2.1, ContinuousLinearMap.comp_zero]
  obtain ⟨W,hW⟩ := exists_linkChartMomentCLM D hm
  let M := W ∘ finiteCoverChartMap g
  have ha : AnalyticAt ℝ (finiteCoverChartMap g) 0 :=
    analyticAt_finiteCoverChartMap g 0 hg
  obtain ⟨h₀,h₁⟩ := finiteCoverChartMap_zero_and_fderiv_zero g
    (fun i => (hg i).differentiableAt) hz hd
  obtain ⟨C,hC,t,ht,hbound⟩ := exists_finiteCoverChartMap_cylHolder_quadratic g
    (fun i => (hg i).contDiffAt) hz hd
  refine ⟨M,‖W‖ * C,mul_nonneg W.opNorm_nonneg hC,min ρ t,lt_min hρ ht,
    (W.analyticAt (finiteCoverChartMap g 0)).comp ha,?_,?_,?_,?_⟩
  · simp only [M, Function.comp_apply, h₀, map_zero]
  · simp only [M, fderiv_comp _ W.differentiableAt ha.differentiableAt,
      W.fderiv,h₁,ContinuousLinearMap.comp_zero]
  · intro u hu hReal
    rw [show M u = W (finiteCoverChartMap g u) from rfl, hW]
    apply integral_congr_ae
    filter_upwards with θ
    obtain ⟨i,x,hx,he⟩ := (existsUnique_integrationCell (momentCoverAtlas D) θ).exists
    have hθ : A.param (D.index i) x = θ := he
    rw [← hθ, simonPrecompactAngularFunction_param D _ hx, simonPrecompactAngularFunction_param D _ hx]
    have hx' := simonPrecompactAngularCell_subset_closedBall D i hx
    have hu' := (norm_le_pi_norm u i).trans_lt (hu.trans_le (min_le_left _ _))
    exact (((hG i).2.2.2 (u i) (mem_ball_zero_iff.mpr hu') x hx' (hReal i x hx')).2 ()).2.2
  · intro N α R B Δ u z hB hsmall hΔ hu hz huz
    obtain ⟨hsize,hdiff⟩ := hbound α R B hB (hsmall.trans_le (min_le_right _ _))
    constructor
    · exact (fluxHolder_comp W α R _ (hsize u hu)).trans_eq (by rw [mul_assoc])
    · simp only [M, Function.comp_apply, ← map_sub]
      exact (fluxHolder_comp W α R _ (hdiff u z Δ hΔ hu hz huz)).trans_eq (by simp only [mul_assoc])

end
end Schauder.Analyticity
