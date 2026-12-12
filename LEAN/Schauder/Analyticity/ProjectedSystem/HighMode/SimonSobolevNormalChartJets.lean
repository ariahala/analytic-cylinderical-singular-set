import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.ChartSobolevTaylorEvaluation
import Schauder.Analyticity.Deduction.SpineTraces.HighModeTraceSobolevRecovery
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderApproximationCover
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonSobolevChartJetCoordinates

/-! # Normal covariant coordinates for the weighted angular height jet -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal SchwartzMap Topology

open private chartBesselPointEvalL_toSchwartz
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonSobolevChartJetCoordinates

noncomputable section

variable {l d n s k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem exists_schwartz_sphericalNormalProjection_coefficient
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (χ : 𝓢(Vec l, ℂ)) (hχ : HasCompactSupport χ)
    (hχsource : tsupport χ ⊆ (A.param i).source) (z : Vec d) (L : Vec d →L[ℝ] ℝ) :
    ∃ c : 𝓢(Vec l, ℂ), ∀ x,
      c x = χ x * (L ((sphericalNormalFiber Γ (A.param i x)).starProjection z) : ℂ) := by
  let f (x : Vec l) := (L ((sphericalNormalFiber Γ (A.param i x)).starProjection z) : ℂ)
  have hf : ContDiffOn ℝ ∞ f (A.param i).source := by
    apply contDiffOn_infty.mpr
    intro j x hx
    exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
      (L.contDiff.contDiffAt.comp x
        ((A.contDiffAt_sphericalNormalProjection hsphere hx j).clm_apply contDiffAt_const))).contDiffWithinAt
  have h : ContDiff ℝ ∞ (fun x => χ x * f x) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ (A.param i).source
    · exact (χ.smooth ⊤).contDiffAt.mul (hf.contDiffAt ((A.param i).open_source.mem_nhds hx))
    · have hzero : (χ : Vec l → ℂ) =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hχsource h))
      apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      rw [show χ y = 0 from hy, zero_mul]
  have hcompact : HasCompactSupport (fun x => χ x * f x) :=
    hχ.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_left
  exact ⟨hcompact.toSchwartzMap h, fun _ => rfl⟩

set_option maxHeartbeats 800000 in
/-- The angular derivative of the divided height, followed by the spherical
normal projection, has a bounded scalar chart realization. On the cutoff
plateau its continuous representative is the actual covariant derivative. -/
theorem exists_dividedChartHeightNormalDirectionCLM
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (v : Vec l)
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec l, ℂ)) (hχ : tsupport χ ⊆ K) (L : Vec d →L[ℝ] ℝ) :
    ∃ T : LinkSobolev A (s + 1) →L[ℝ] H^{(s : ℝ)}(Vec l),
      ∀ (u : SmoothNormalSection A) (r : ℝ) (x : Vec l), (∀ᶠ y in 𝓝 x, χ y = 1) →
        chartBesselPointEvalL hs (Nat.cast_nonneg s) x
          (T (r⁻¹ • smoothLinkSobolev A hsphere (s + 1) u)) =
        r⁻¹ • (L ((sphericalNormalFiber Γ (A.param i x)).starProjection
          (fderiv ℝ (fun y => (u.val (A.param i y)).val) x v)) : ℂ) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let c (a : Fin d) : ComplexVec d →L[ℂ] ℂ := EuclideanSpace.proj a
  let N (x : Vec l) := (sphericalNormalFiber Γ (A.param i x)).starProjection
  have hc : HasCompactSupport χ := hK.of_isClosed_subset (isClosed_tsupport χ) hχ
  choose a ha using fun j : Fin d => exists_schwartz_sphericalNormalProjection_coefficient
    hsphere i χ hc (hχ.trans hKi) (e j) L
  choose B hB using fun j : Fin d => exists_dividedChartHeightDirectionCLM
    hsphere i v hs hK hKi χ hχ (c j)
  let C (j : Fin d) := SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (a j)
  let M (j : Fin d) := ((BesselPotentialSpace.mulCLM hs (C j)).restrictScalars ℝ).comp (B j)
  refine ⟨∑ j, M j, fun u r x hx => ?_⟩
  let F (y : Vec l) := (u.val (A.param i y)).val
  let w := fderiv ℝ F x v
  have hχx : χ x = 1 := hx.self_of_nhds
  have hd : DifferentiableAt ℝ F x := by
    have hxχ : x ∈ Function.support (χ : Vec l → ℂ) := by
      change χ x ≠ 0
      rw [hχx]
      exact one_ne_zero
    have hxK : x ∈ K := hχ (subset_tsupport _ hxχ)
    exact ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds (hKi hxK))).differentiableAt
      (by norm_num)
  have hcoordinate (j : Fin d) :
      (fderiv ℝ (fun y => c j (euclideanOfReal (F y))) x) v = (w j : ℂ) := by
    let P := (c j).restrictScalars ℝ |>.comp (euclideanOfRealCLM d)
    change (fderiv ℝ (P ∘ F) x) v = _
    rw [(P.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  have hcoord_e (j : Fin d) : e.repr w j = w j := rfl
  let E := chartBesselPointEvalL hs (Nat.cast_nonneg s) x
  change E ((∑ j, M j) (r⁻¹ • smoothLinkSobolev A hsphere (s + 1) u)) =
    r⁻¹ • (L (N x w) : ℂ)
  rw [sum_apply, map_sum]
  calc
    _ = ∑ j : Fin d, (L (N x (e j)) : ℂ) * (r⁻¹ • (w j : ℂ)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      change E (BesselPotentialSpace.mulCLM hs (C j)
        (B j (r⁻¹ • smoothLinkSobolev A hsphere (s + 1) u))) = _
      rw [chartBesselPointEvalL_mulCLM, chartBesselPointEvalL_toSchwartz, ha,
        hχx, one_mul, hB j u r x hx, hcoordinate]
    _ = r⁻¹ • (L (N x w) : ℂ) := by
      calc
        _ = r⁻¹ • (∑ j : Fin d, (L (N x (e j)) : ℂ) * (w j : ℂ)) := by
          rw [Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [mul_smul_comm]
        _ = _ := by
          congr 1
          conv_rhs => rw [← e.sum_repr w]
          rw [map_sum, map_sum, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcoord_e, map_smul, map_smul, smul_eq_mul, Complex.ofReal_mul, mul_comm]

/-- A bounded local observation of the normalized height inherits a Hölder
bound in angular order `s+2` from the mixed solution norm and the geometric
identification of the angular Hessian. This applies to the chart operators
for the first and second angular derivatives at target order `s`. -/
theorem cylHolder_normalizedHeightChart_le_of_cylMinimalXOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (T : LinkSobolev A (s + 2) →L[ℝ] F) (k : ℕ) (α : ℝ≥0) (R : ℝ) {B : ℝ≥0}
    {zH : Point n → LinkSobolev A s} {z₀ : Point n → Vec d}
    {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s} {Q : Point n → LinkSobolev A (s + 2)}
    (hX : cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞))
    (hLower : ∀ p ∈ cylinder n R,
      lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q p) = p.1⁻¹ • zH p)
    (hHessian : ∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
      metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) zH p)) :
    let b := B + (d : ℝ≥0) * B
    let K := linkSobolevSecondDerivativeRecoveryConstant A s * (B + (b + b))
    cylHolder α R (fun p => T (Q p)) ≤ (‖T‖₊ : ℝ≥0∞) * ((K + K : ℝ≥0) : ℝ≥0∞) := by
  intro b C
  refine (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R Q).trans ?_
  gcongr
  exact cylHolder_highNormalized_le_of_cylMinimalXOn A hsphere hs k α R hX hLower hHessian

/-- The angular derivative of the normalized height has a bounded chart
array whose entries are the actual normal covariant coordinates on every
closed core. The two extra angular orders are recovered from the mixed norm
by `cylHolder_normalizedHeightChart_le_of_cylMinimalXOn`. -/
theorem AnnularChartCover.exists_normalHeightAngularChartArrayCLM (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ)) :
    ∃ T : LinkSobolev A (s + 2) →L[ℝ] (Fin D.count → Fin l → Fin d → H^{(s : ℝ)}(Vec l)),
      ∀ (u : SmoothNormalSection A) (i : Fin D.count) (j : Fin l) (a : Fin d)
        (x : Vec l), x ∈ closedBall (D.center i) (D.radius i) →
        chartBesselPointEvalL hs (Nat.cast_nonneg s) x (T (smoothLinkSobolev A hsphere (s + 2) u) i j a) =
          ((((sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection
            (fderiv ℝ (fun y => (u.val (A.param (D.index i) y)).val) x
              (EuclideanSpace.single j 1))) a : ℝ) : ℂ) := by
  obtain ⟨_, χ, _, _, hχ⟩ := D.exists_holderApproximationCover
  let ψ (i : Fin D.count) : 𝓢(Vec l, ℂ) :=
    ((hχ i).2.2.2.2.1.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hχ i).1)
  have hψ (i : Fin D.count) : tsupport (ψ i) ⊆ closedBall (D.center i) (2 * D.radius i) := by
    have heq : Function.support (fun x => (χ i x : ℂ)) = Function.support (χ i) := by
      ext x
      exact not_congr Complex.ofReal_eq_zero
    change closure (Function.support (fun x => (χ i x : ℂ))) ⊆ _
    rw [heq]
    exact ((hχ i).2.2.2.2.2).trans ball_subset_closedBall
  have hPlateau (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ∀ᶠ y in 𝓝 x, ψ i y = 1 := by
    filter_upwards [(hχ i).2.2.2.1 x hx] with y hy
    change (χ i y : ℂ) = 1
    rw [hy, Complex.ofReal_one]
  choose T hT using fun i (j : Fin l) (a : Fin d) =>
    exists_dividedChartHeightNormalDirectionCLM hsphere (D.index i) (EuclideanSpace.single j 1) hs
      (isCompact_closedBall _ _) (D.good i).2 (ψ i) (hψ i) (EuclideanSpace.proj a)
  let P := lowerLinkSobolevCLM A (show s + 1 ≤ s + 2 by omega)
  refine ⟨ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (fun j =>
    ContinuousLinearMap.pi (fun a => (T i j a).comp P))), fun u i j a x hx => ?_⟩
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, P,
    lowerLinkSobolevCLM_smoothLinkSobolev]
  simpa only [inv_one, one_smul, PiLp.proj_apply] using hT i j a u 1 x (hPlateau i x hx)

end

end Schauder.Analyticity
