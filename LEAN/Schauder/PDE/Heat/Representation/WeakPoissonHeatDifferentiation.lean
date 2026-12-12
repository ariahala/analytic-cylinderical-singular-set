import Schauder.PDE.Heat.Convolution.CompactSupportHeatTimeDifferentiation
import Schauder.PDE.Heat.Kernel.HeatEquationByDilation
import Schauder.PDE.Heat.Kernel.HeatKernel
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

namespace Schauder

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

/-- For compactly supported weak Poisson data, the positive-time derivative of
the heat convolution of `u` is the heat convolution of its weak Laplacian `F`. -/
theorem hasDerivAt_heatConvolution_of_compactSupport_weakPoisson
    {N M : ℕ} {u F : Vec N → Vec M}
    (hu : Integrable u) (hcu : HasCompactSupport u)
    (hF : Integrable F) (hcF : HasCompactSupport F)
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
      (∫ y, (∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ φ z (e i)) y (e i)) • u y) =
        ∫ y, φ y • F y)
    (x : Vec N) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => ∫ y, heatKernel s (x - y) • u y)
      (∫ y, heatKernel t (x - y) • F y) t := by
  let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
  let lap (f : Vec N → ℝ) (y : Vec N) :=
    ∑ i : Fin N, fderiv ℝ (fun z : Vec N => fderiv ℝ f z (e i)) y (e i)
  let K : Vec N → ℝ := heatKernel t
  let A (y : Vec N) := x - y
  let q (y : Vec N) := K (A y)
  let D (y : Vec N) := deriv (fun s : ℝ => heatKernel s (A y)) t
  have hheat (y : Vec N) : D y = lap K (A y) :=
    heatKernel_time_derivative_eq_coordinate_laplacian ht (A y)
  have htime : HasDerivAt (fun s : ℝ => ∫ y, heatKernel s (x - y) • u y)
      (∫ y, D y • u y) t := by
    simpa only [hheat, lap, K, A, e] using
      (hasDerivAt_heatKernel_convolution_of_integrable_compactSupport hu hcu x ht)

  have hK : ContDiff ℝ ∞ K := by
    let c : ℝ := ((Real.sqrt t ^ N) * (∫ z : Vec N, heatGaussian z))⁻¹
    have hprofile : K = fun z : Vec N => c * Real.exp (-⟪z, z⟫ * (4 * t)⁻¹) := by
      funext z
      simp only [K, heatKernel, heatGaussian_inv_sqrt_smul ht, c,
        ← real_inner_self_eq_norm_sq, div_eq_mul_inv]
    have hinner : ContDiff ℝ ∞ (fun z : Vec N => ⟪z, z⟫) :=
      ContDiff.inner ℝ contDiff_id contDiff_id
    rw [hprofile]
    exact contDiff_const.mul (hinner.neg.mul contDiff_const).exp
  have hq : ContDiff ℝ ∞ q := hK.comp (contDiff_const.sub contDiff_id)
  have hK₂ : ContDiff ℝ 2 K := hK.of_le (by decide)
  have hA (y : Vec N) :
      HasFDerivAt A (-ContinuousLinearMap.id ℝ (Vec N)) y := by
    have hc : HasFDerivAt (fun _ : Vec N => x) (0 : Vec N →L[ℝ] Vec N) y :=
      hasFDerivAt_const (𝕜 := ℝ) _ _
    have hsub := hc.sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have hfun : ((fun _ : Vec N => x) - id) = A := by
      funext z
      rfl
    rw [hfun, zero_sub] at hsub
    exact hsub

  -- Reflection contributes one minus sign to each coordinate differentiation.
  let g (i : Fin N) (z : Vec N) := fderiv ℝ K z (e i)
  have hg (i : Fin N) : Differentiable ℝ (g i) := by
    have hd : ContDiff ℝ 1 (fderiv ℝ K) := hK₂.fderiv_right (by norm_num)
    exact (hd.clm_apply contDiff_const).differentiable one_ne_zero
  have hfirst (i : Fin N) :
      (fun y : Vec N => fderiv ℝ q y (e i)) = fun y => -g i (A y) := by
    funext y
    have hd := ((hK₂.differentiable (by norm_num) (A y)).hasFDerivAt).comp y (hA y)
    change HasFDerivAt q ((fderiv ℝ K (A y)).comp
      (-ContinuousLinearMap.id ℝ (Vec N))) y at hd
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, g]
  have hsecond (i : Fin N) (y : Vec N) :
      fderiv ℝ (fun z : Vec N => fderiv ℝ q z (e i)) y (e i) =
        fderiv ℝ (g i) (A y) (e i) := by
    have hd : HasFDerivAt (fun z : Vec N => -g i (A z))
        (-((fderiv ℝ (g i) (A y)).comp (-ContinuousLinearMap.id ℝ (Vec N)))) y :=
      (((hg i) (A y)).hasFDerivAt.comp y (hA y)).neg
    rw [hfirst i, hd.fderiv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_neg, neg_neg]
  have hlap (y : Vec N) : lap q y = D y := by
    rw [hheat]
    exact Finset.sum_congr rfl (fun i _ => hsecond i y)

  have hcompact : IsCompact (tsupport u ∪ tsupport F) :=
    (show IsCompact (tsupport u) from hcu).union hcF
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Vec N)).mp hcompact.isBounded
  let r : ℝ := max R 0 + 1
  have hRr : R < r := by
    dsimp only [r]
    linarith only [le_max_left R (0 : ℝ)]
  let b : ContDiffBump (0 : Vec N) :=
    ⟨r, r + 1, by
      dsimp only [r]
      linarith only [le_max_right R (0 : ℝ)], by linarith⟩
  let φ (y : Vec N) := b y * q y
  have hφ : ContDiff ℝ ∞ φ := b.contDiff.mul hq
  have hb : IsCompact (tsupport (b : Vec N → ℝ)) := b.hasCompactSupport
  have hφc : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    apply hb.of_isClosed_subset isClosed_closure
    apply closure_mono
    intro y hy
    change φ y ≠ 0 at hy
    change b y ≠ 0
    intro hz
    exact hy (by simp only [φ, hz, zero_mul])

  have hval (y : Vec N) (hy : y ∈ ball (0 : Vec N) r) : φ y = q y := by
    have hb₁ : b y = 1 := b.one_of_mem_closedBall (ball_subset_closedBall hy)
    simp only [φ, hb₁, one_mul]
  have hgrad (i : Fin N) (y : Vec N) (hy : y ∈ ball (0 : Vec N) r) :
      fderiv ℝ φ y (e i) = fderiv ℝ q y (e i) := by
    have heq : φ =ᶠ[𝓝 y] q := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hval z hz
    rw [heq.fderiv_eq (𝕜 := ℝ)]
  have hcut (y : Vec N) (hy : y ∈ ball (0 : Vec N) r) : lap φ y = D y := by
    rw [← hlap y]
    apply Finset.sum_congr rfl
    intro i _
    have heq : (fun z : Vec N => fderiv ℝ φ z (e i)) =ᶠ[𝓝 y]
        (fun z : Vec N => fderiv ℝ q z (e i)) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hgrad i z hz
    rw [heq.fderiv_eq (𝕜 := ℝ)]

  have hinside : tsupport u ∪ tsupport F ⊆ ball (0 : Vec N) r :=
    hR.trans (ball_subset_ball hRr.le)
  have hoff {f : Vec N → Vec M} {y : Vec N} (hy : y ∉ tsupport f) : f y = 0 := by
    by_contra hne
    exact hy (subset_closure (show y ∈ Function.support f from hne))
  have hleft : (∫ y, D y • u y) = ∫ y, lap φ y • u y := by
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change D y • u y = lap φ y • u y
    by_cases hy : y ∈ tsupport u
    · rw [hcut y (hinside (Or.inl hy))]
    · simp only [hoff hy, smul_zero]
  have hright : (∫ y, φ y • F y) = ∫ y, q y • F y := by
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change φ y • F y = q y • F y
    by_cases hy : y ∈ tsupport F
    · rw [hval y (hinside (Or.inr hy))]
    · simp only [hoff hy, smul_zero]
  have hderiv : (∫ y, D y • u y) = ∫ y, q y • F y :=
    hleft.trans ((hweak φ hφ hφc).trans hright)
  rw [hderiv] at htime
  exact htime

end Schauder
