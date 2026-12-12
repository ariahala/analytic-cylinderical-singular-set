import Schauder.Estimates.Translation.DimensionOne.RadialReflection
import Schauder.PDE.Radial.Coordinates.FlatRadialRayCoordinates

/-! The radial derivative of the differentiable even lift vanishes at the spine. -/

namespace Schauder

open Filter Set
open scoped ContDiff Topology

/-- After reflection, the two-sided differentiable representative gives the zero
radial derivative trace on the positive half-cylinder. -/
theorem translation_one_radial_trace_zero_of_even_lift {n d : ℕ}
    (v : Point n → Vec d) (V : Vec (1 + n) → Vec d)
    (hV : ContDiffOn ℝ 1 V (Metric.ball 0 (3 / 4)))
    (heq : let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
      EqOn V (fun x => v (‖(L x).1‖, (L x).2))
        (Metric.ball 0 (3 / 4) \ {x | (L x).1 = 0}))
    {y : Vec n} (hy : y ∈ Metric.ball 0 (1 / 2)) :
    has_spine_value (1 / 2) (dirDeriv (radialDir n) v) y 0 := by
  let J : Point n →L[ℝ] Vec (1 + n) := flatRadialRay (0 : Fin 1)
  let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
  let R := reflectRadial n
  let O : Set (Vec (1 + n)) := Metric.ball 0 (3 / 4)
  let P : Set (Point n) := cylinder n (1 / 2)
  let G := V ∘ J
  let p₀ : Point n := (0, y)
  have hR₀ : R p₀ = p₀ := by simp [R, p₀]
  have hj₀ : J p₀ ∈ O := by
    have h := norm_sq_flatRadialRay (0 : Fin 1) p₀
    change ‖J p₀‖ ^ 2 = (0 : ℝ) ^ 2 + ‖y‖ ^ 2 at h
    have hnorm : ‖J p₀‖ = ‖y‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simpa using h)
    change J p₀ ∈ Metric.ball (0 : Vec (1 + n)) (3 / 4)
    rw [Metric.mem_ball, dist_zero_right, hnorm]
    exact (by simpa only [Metric.mem_ball, dist_zero_right] using hy :
      ‖y‖ < (1 / 2 : ℝ)).trans (by norm_num)
  have hnorm (p : Point n) : ‖(L (J p)).1‖ = |p.1| := by
    change ‖((EuclideanSpace.finAddEquivProd : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n)
      (flatRadialRay (0 : Fin 1) p)).1‖ = |p.1|
    rw [finAddEquivProd_flatRadialRay]
    simp only [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs]
  have hval (p : Point n) (hp : J p ∈ O) (h0 : p.1 ≠ 0) :
      G p = v (|p.1|, p.2) := by
    have hnon : (L (J p)).1 ≠ 0 := by
      intro h
      exact (abs_pos.mpr h0).ne' (by rw [← hnorm p, h, norm_zero])
    have h := heq (show J p ∈ O \ {x | (L x).1 = 0} from ⟨hp, hnon⟩)
    change G p = v (‖(L (J p)).1‖, (L (J p)).2) at h
    rw [hnorm, show (L (J p)).2 = p.2 from
      congrArg Prod.snd (finAddEquivProd_flatRadialRay (0 : Fin 1) p)] at h
    exact h
  have hNear : ∀ᶠ p in 𝓝 p₀, J p ∈ O :=
    J.continuous.continuousAt (Metric.isOpen_ball.mem_nhds hj₀)
  have hNearR : ∀ᶠ p in 𝓝 p₀, J (R p) ∈ O := by
    have h : J (R p₀) ∈ O := by rwa [hR₀]
    exact (J.continuous.comp R.continuous).continuousAt (Metric.isOpen_ball.mem_nhds h)
  have hEven : G ∘ R =ᶠ[𝓝 p₀] G := by
    filter_upwards [hNear, hNearR] with p hp hRp
    by_cases h0 : p.1 = 0
    · have hfix : R p = p := by ext <;> simp [R, h0]
      change G (R p) = G p
      rw [hfix]
    · have hR : (R p).1 ≠ 0 := by simpa [R] using h0
      change G (R p) = G p
      rw [hval (R p) hRp hR, hval p hp h0]
      simp [R]
  have hg : ContDiffAt ℝ 1 G p₀ :=
    (hV.contDiffAt (Metric.isOpen_ball.mem_nhds hj₀)).comp p₀ J.contDiff.contDiffAt
  have hD : HasFDerivAt G (fderiv ℝ G p₀) (R p₀) := by
    rw [hR₀]
    exact (hg.differentiableAt (by decide)).hasFDerivAt
  have hC := (hD.comp p₀ R.toContinuousLinearMap.hasFDerivAt).fderiv
  have hDeriv : fderiv ℝ (G ∘ R) p₀ = (fderiv ℝ G p₀).comp R.toContinuousLinearMap := hC
  rw [hEven.fderiv_eq] at hDeriv
  have hDir := congrArg (fun D : Point n →L[ℝ] Vec d => D (radialDir n)) hDeriv
  have hRdir : R (radialDir n) = -radialDir n := by simp [R, radialDir]
  have hneg : dirDeriv (radialDir n) G p₀ = -dirDeriv (radialDir n) G p₀ := by
    simpa only [dirDeriv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hRdir, map_neg] using hDir
  have hzero : dirDeriv (radialDir n) G p₀ = 0 := by
    let a := dirDeriv (radialDir n) G p₀
    have htwo : (2 : ℝ) • a = 0 := by
      calc
        (2 : ℝ) • a = a + a := two_smul ℝ a
        _ = (-a) + a := congrArg (fun t => t + a) hneg
        _ = 0 := neg_add_cancel a
    exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)
  have hP : IsOpen P := isOpen_Ioo.prod Metric.isOpen_ball
  have hE : EqOn v G P := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1.1
    have hJp : J p ∈ O := Metric.ball_subset_ball (by norm_num : (23 / 32 : ℝ) ≤ 3 / 4)
      (flatRadialRay_halfCylinder_mem_ball (0 : Fin 1) hp)
    rw [hval p hJp hp0.ne', abs_of_pos hp0]
  have hED : EqOn (dirDeriv (radialDir n) v) (dirDeriv (radialDir n) G) P := by
    intro p hp
    have hev : v =ᶠ[𝓝 p] G := Filter.eventually_of_mem (hP.mem_nhds hp) fun q hq => hE hq
    simp only [dirDeriv, hev.fderiv_eq]
  have hc : ContinuousAt (dirDeriv (radialDir n) G) p₀ :=
    ((hg.fderiv_right (m := 0) (by norm_num)).clm_apply contDiffAt_const).continuousAt
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := P))
  rw [hzero] at ht
  change Tendsto (dirDeriv (radialDir n) v) (nhdsWithin p₀ P) (𝓝 0)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin (s := P) (a := p₀)] with p hp using (hED hp).symm

end Schauder
