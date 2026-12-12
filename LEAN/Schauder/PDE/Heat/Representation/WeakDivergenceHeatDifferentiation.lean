import Schauder.PDE.Heat.Representation.WeakPoissonHeatDifferentiation
import Schauder.PDE.Heat.Convolution.CompactSupportHeatTimeDifferentiation
import Schauder.PDE.Heat.Kernel.HeatEquationByDilation

namespace Schauder

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

/-- For compactly supported weak data satisfying `ΔU = F + div A`, the
positive-time derivative of the heat convolution is the convolution with `F`
plus the coordinate kernel derivatives convolved with the components of `A`. -/
theorem hasDerivAt_heatConvolution_of_compactSupport_weakDivergence
    {N M : ℕ} {U F : Vec N → Vec M} {A : Fin N → Vec N → Vec M}
    (hU : Integrable U) (hcU : HasCompactSupport U)
    (_hF : Integrable F) (hcF : HasCompactSupport F)
    (_hA : ∀ i, Integrable (A i)) (hcA : ∀ i, HasCompactSupport (A i))
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
      (∫ y, (∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ φ z (e i)) y (e i)) • U y) =
        (∫ y, φ y • F y) - ∑ i : Fin N, (∫ y, fderiv ℝ φ y (e i) • A i y))
    (x : Vec N) {t : ℝ} (ht : 0 < t) :
    let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    HasDerivAt (fun s : ℝ => ∫ y, heatKernel s (x - y) • U y)
      ((∫ y, heatKernel t (x - y) • F y) +
        ∑ i : Fin N, (∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • A i y)) t := by
  let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
  let lap (f : Vec N → ℝ) (y : Vec N) :=
    ∑ i : Fin N, fderiv ℝ (fun z : Vec N => fderiv ℝ f z (e i)) y (e i)
  let K : Vec N → ℝ := heatKernel t
  let ρ (y : Vec N) := x - y
  let q (y : Vec N) := K (ρ y)
  let D (y : Vec N) := deriv (fun s : ℝ => heatKernel s (ρ y)) t
  have hheat (y : Vec N) : D y = lap K (ρ y) :=
    heatKernel_time_derivative_eq_coordinate_laplacian ht (ρ y)
  have htime : HasDerivAt (fun s : ℝ => ∫ y, heatKernel s (x - y) • U y)
      (∫ y, D y • U y) t := by
    simpa only [hheat, lap, K, ρ, e] using
      (hasDerivAt_heatKernel_convolution_of_integrable_compactSupport hU hcU x ht)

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
  have hρ (y : Vec N) : HasFDerivAt ρ (-ContinuousLinearMap.id ℝ (Vec N)) y := by
    have hc : HasFDerivAt (fun _ : Vec N => x) (0 : Vec N →L[ℝ] Vec N) y :=
      hasFDerivAt_const (𝕜 := ℝ) _ _
    have hsub := hc.sub (hasFDerivAt_id (𝕜 := ℝ) y)
    have hfun : ((fun _ : Vec N => x) - id) = ρ := rfl
    rw [hfun, zero_sub] at hsub
    exact hsub

  -- Reflection gives one minus sign in the first derivative and two in the second.
  let g (i : Fin N) (z : Vec N) := fderiv ℝ K z (e i)
  have hg (i : Fin N) : Differentiable ℝ (g i) := by
    have hd : ContDiff ℝ 1 (fderiv ℝ K) := hK₂.fderiv_right (by norm_num)
    exact (hd.clm_apply contDiff_const).differentiable one_ne_zero
  have hfirst (i : Fin N) :
      (fun y : Vec N => fderiv ℝ q y (e i)) = fun y => -g i (ρ y) := by
    funext y
    have hd := ((hK₂.differentiable (by norm_num) (ρ y)).hasFDerivAt).comp y (hρ y)
    change HasFDerivAt q ((fderiv ℝ K (ρ y)).comp
      (-ContinuousLinearMap.id ℝ (Vec N))) y at hd
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply,
      ContinuousLinearMap.id_apply, map_neg, g]
  have hsecond (i : Fin N) (y : Vec N) :
      fderiv ℝ (fun z : Vec N => fderiv ℝ q z (e i)) y (e i) =
        fderiv ℝ (g i) (ρ y) (e i) := by
    have hd : HasFDerivAt (fun z : Vec N => -g i (ρ z))
        (-((fderiv ℝ (g i) (ρ y)).comp (-ContinuousLinearMap.id ℝ (Vec N)))) y :=
      (((hg i) (ρ y)).hasFDerivAt.comp y (hρ y)).neg
    rw [hfirst i, hd.fderiv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_neg, neg_neg]
  have hlap (y : Vec N) : lap q y = D y := by
    rw [hheat]
    exact Finset.sum_congr rfl (fun i _ => hsecond i y)

  -- One ball contains all the supports, including the finite family of components.
  let S : Set (Vec N) := (tsupport U ∪ tsupport F) ∪ (⋃ i : Fin N, tsupport (A i))
  have hSA : IsCompact (⋃ i : Fin N, tsupport (A i)) :=
    isCompact_iUnion fun i => hcA i
  have hS : IsCompact S :=
    ((show IsCompact (tsupport U) from hcU).union hcF).union hSA
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_ball (0 : Vec N)).mp hS.isBounded
  let r : ℝ := max R 0 + 1
  have hRr : R < r := by
    dsimp only [r]
    linarith only [le_max_left R (0 : ℝ)]
  have hinside : S ⊆ ball (0 : Vec N) r := hR.trans (ball_subset_ball hRr.le)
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

  -- Local equality suffices in each integral because the data vanish off the ball.
  have hreplace {v : Vec N → Vec M} (hv : tsupport v ⊆ ball (0 : Vec N) r)
      {f f' : Vec N → ℝ} (heq : ∀ y ∈ ball (0 : Vec N) r, f y = f' y) :
      (∫ y, f y • v y) = ∫ y, f' y • v y := by
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change f y • v y = f' y • v y
    by_cases hy : y ∈ ball (0 : Vec N) r
    · rw [heq y hy]
    · have hz : v y = 0 := by
        by_contra hne
        exact hy (hv (subset_closure (show y ∈ Function.support v from hne)))
      simp only [hz, smul_zero]
  have hleft : (∫ y, D y • U y) = ∫ y, lap φ y • U y :=
    hreplace (fun _ hy => hinside (Or.inl (Or.inl hy))) (fun y hy => (hcut y hy).symm)
  have hright : (∫ y, φ y • F y) = ∫ y, q y • F y :=
    hreplace (fun _ hy => hinside (Or.inl (Or.inr hy))) hval
  have hdiv (i : Fin N) : (∫ y, fderiv ℝ φ y (e i) • A i y) =
      -(∫ y, g i (ρ y) • A i y) := by
    calc
      (∫ y, fderiv ℝ φ y (e i) • A i y) =
          ∫ y, (-g i (ρ y)) • A i y :=
        hreplace (fun _ hy => hinside (Or.inr (mem_iUnion.mpr ⟨i, hy⟩)))
          (fun y hy => (hgrad i y hy).trans (congrFun (hfirst i) y))
      _ = -(∫ y, g i (ρ y) • A i y) := by
        simp only [neg_smul, integral_neg]
  have hsum : (∑ i : Fin N, (∫ y, fderiv ℝ φ y (e i) • A i y)) =
      -(∑ i : Fin N, (∫ y, g i (ρ y) • A i y)) := by
    simp only [hdiv, Finset.sum_neg_distrib]
  have hderiv : (∫ y, D y • U y) =
      (∫ y, q y • F y) + ∑ i : Fin N, (∫ y, g i (ρ y) • A i y) := by
    calc
      (∫ y, D y • U y) = (∫ y, lap φ y • U y) := hleft
      _ = (∫ y, φ y • F y) - ∑ i : Fin N, (∫ y, fderiv ℝ φ y (e i) • A i y) :=
        hweak φ hφ hφc
      _ = (∫ y, q y • F y) + ∑ i : Fin N, (∫ y, g i (ρ y) • A i y) := by
        rw [hright, hsum, sub_neg_eq_add]
  rw [hderiv] at htime
  exact htime

end Schauder
