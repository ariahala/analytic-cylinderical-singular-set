import Schauder.HarmonicMapFixedEstimate
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open MeasureTheory Bundle
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

theorem LinkAtlas.memLp_hmWeightedJet_zero_of_continuous
    (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3) (hu : Continuous u)
    (t : LinkJetIndex P 0) :
    MemLp (hmWeightedJet P u t) 2 (volume : Measure (Vec 2)) := by
  rcases t with ⟨j, i, a⟩
  have hj : j = 0 := Fin.eq_zero j
  subst j
  let μ : Measure (Vec 2) := volume
  let x := P.param i
  let S := P.integrationCell i
  let D (p : Vec 2) := Real.sqrt (linkChartMetric x p).det
  let F (p : Vec 2) := Real.sqrt (D p) • u (x p)
  have hjet : hmWeightedJet P (s := 0) u ⟨0, i, a⟩ = S.indicator F := by
    simp [hmWeightedJet, hmChartJet, S, F, D, x]
  rw [hjet]
  have hS : MeasurableSet S := P.measurableSet_integrationCell i
  have hsub : S ⊆ x.source := fun _ hp => hp.1
  have hD : ContinuousOn D x.source := by
    let f (p : Vec 2) := (x p).val
    have hf : ContDiffOn ℝ (1 : ℕ) f x.source := P.smooth_param i 1
    have hdf : ContinuousOn (fderiv ℝ f) x.source := by
      first
      | exact hf.continuousOn_fderiv_of_isOpen x.open_source (by norm_num)
      | intro p hp
        exact ((hf.contDiffAt (x.open_source.mem_nhds hp)).continuousAt_fderiv
          (by norm_num)).continuousWithinAt
    have hentry (b c : Fin 2) :
        ContinuousOn (fun p => linkChartMetric x p b c) x.source := by
      change ContinuousOn (fun p =>
        ⟪fderiv ℝ f p (EuclideanSpace.single b 1),
          fderiv ℝ f p (EuclideanSpace.single c 1)⟫_ℝ) x.source
      exact (hdf.clm_apply continuousOn_const).inner (hdf.clm_apply continuousOn_const)
    unfold D
    apply Real.continuous_sqrt.comp_continuousOn
    simp_rw [Matrix.det_fin_two]
    exact ((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0))
  have hx : ContinuousOn x x.source :=
    fun p hp => (x.continuousAt hp).continuousWithinAt
  have huChart : ContinuousOn (fun p => u (x p)) x.source :=
    hu.comp_continuousOn hx
  have hF : ContinuousOn F x.source :=
    (Real.continuous_sqrt.comp_continuousOn hD).smul huChart
  have hFmeas : AEStronglyMeasurable F (μ.restrict S) :=
    (hF.mono hsub).aestronglyMeasurable hS
  have hmeas : AEStronglyMeasurable (S.indicator F) μ := by
    first
    | exact (aestronglyMeasurable_indicator_iff hS).2 hFmeas
    | exact hFmeas.indicator hS

  letI := P.chartedSpace
  letI := P.isManifold
  letI : CompactSpace hmSphere := isCompact_iff_compactSpace.mp P.compact_link
  letI : IsFiniteMeasure P.riemannianVolume := by
    letI : RiemannianBundle
        (fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ) :=
      ⟨P.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle P.inducedMetric
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Vec 2)) (n := ∞) (F := Vec 2)
      (V := fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ)
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere)
    infer_instance
  have hvolume {T : Set (Vec 2)} (hT : MeasurableSet T) (hTx : T ⊆ x.source) :
      (P.riemannianVolume (x '' T)).toReal = ∫ p in T, D p ∂μ := by
    simpa [x, D, μ, measureReal_def, smul_eq_mul] using
      (P.setIntegral_riemannianVolume_param_image (i := i) hT hTx
        (fun _ => (1 : ℝ)))

  -- On a nonempty chart, a smaller closed ball shows that the image has
  -- positive volume. Thus the integral over the source is not the
  -- zero value assigned to a nonintegrable function.
  have hDsource : IntegrableOn D x.source μ := by
    by_cases hne : x.source.Nonempty
    · obtain ⟨p, hp⟩ := hne
      have hpD : 0 < D p := Real.sqrt_pos.2 (P.posDef_chartMetric hp).det_pos
      have hDp := (hD p hp).continuousAt (x.open_source.mem_nhds hp)
      have hnear : {q | q ∈ x.source ∧ D p / 2 < D q} ∈ 𝓝 p :=
        Filter.inter_mem (x.open_source.mem_nhds hp)
          (hDp (Ioi_mem_nhds (show D p / 2 < D p by linarith)))
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
      let K := Metric.closedBall p (r / 2)
      have hK (q : Vec 2) (hq : q ∈ K) : q ∈ x.source ∧ D p / 2 < D q := by
        apply hball
        exact Metric.mem_ball.mpr
          ((Metric.mem_closedBall.mp hq).trans_lt (show r / 2 < r by linarith))
      have hKc : IsCompact K := isCompact_closedBall p (r / 2)
      have hKm := hKc.measurableSet
      have hKx : K ⊆ x.source := fun q hq => (hK q hq).1
      have hKf : μ K < ⊤ := hKc.measure_lt_top
      letI : IsFiniteMeasure (μ.restrict K) :=
        ⟨by simpa only [Measure.restrict_apply_univ] using hKf⟩
      have hKD : Integrable D (μ.restrict K) := by
        first
        | exact ContinuousOn.integrableOn_compact hKc (hD.mono hKx)
        | exact (hD.mono hKx).integrableOn_compact hKc
      have hKpos : 0 < μ K := by
        have hb : 0 < μ (Metric.ball p (r / 2)) :=
          Metric.isOpen_ball.measure_pos μ (Metric.nonempty_ball.mpr (by linarith))
        exact hb.trans_le (measure_mono Metric.ball_subset_closedBall)
      have hconst : 0 < ∫ _q in K, D p / 2 ∂μ := by
        simpa [measureReal_def, smul_eq_mul] using
          (mul_pos (ENNReal.toReal_pos hKpos.ne' hKf.ne)
            (half_pos hpD))
      have hKint : 0 < ∫ q in K, D q ∂μ := by
        apply hconst.trans_le
        apply integral_mono_ae (integrable_const (D p / 2)) hKD
        filter_upwards [ae_restrict_mem hKm] with q hq
        exact (hK q hq).2.le
      have hKvol : 0 < P.riemannianVolume (x '' K) := by
        by_contra! hz
        rw [← hvolume hKm hKx, le_antisymm hz bot_le, ENNReal.toReal_zero] at hKint
        exact (lt_irrefl 0) hKint
      have hsourcevol : 0 < P.riemannianVolume (x '' x.source) :=
        hKvol.trans_le (measure_mono (Set.image_mono hKx))
      have hsourceint : 0 < ∫ q in x.source, D q ∂μ := by
        rw [← hvolume x.open_source.measurableSet (fun _ hq => hq)]
        exact ENNReal.toReal_pos hsourcevol.ne' (measure_ne_top _ _)
      by_contra hn
      rw [integral_undef hn] at hsourceint
      exact (lt_irrefl 0) hsourceint
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have hDcell : Integrable D (μ.restrict S) := hDsource.mono_set hsub

  obtain ⟨θ, _, hθ⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set hmSphere).Nonempty from ⟨x 0, Set.mem_univ _⟩)
    (hu.norm.pow 2).continuousOn
  let M : ℝ := ‖u θ‖ ^ 2
  have hM (z : hmSphere) : ‖u z‖ ^ 2 ≤ M := hθ (Set.mem_univ z)
  have hsq : (fun p => ‖S.indicator F p‖ ^ 2) =
      S.indicator (fun p => D p * ‖u (x p)‖ ^ 2) := by
    funext p
    by_cases hp : p ∈ S
    · simp only [Set.indicator_of_mem hp]
      change ‖Real.sqrt (D p) • u (x p)‖ ^ 2 = D p * ‖u (x p)‖ ^ 2
      have hDp : 0 ≤ D p := Real.sqrt_nonneg _
      rw [norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg (D p)), Real.sq_sqrt hDp]
    · simp [Set.indicator_of_notMem hp]
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  rw [hsq, integrable_indicator_iff hS]
  refine (hDcell.const_mul M).mono' ?_ ?_
  · exact ((hD.mul (huChart.norm.pow 2)).mono hsub).aestronglyMeasurable hS
  · filter_upwards with p
    have hDp : 0 ≤ D p := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hDp (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hM (x p)) hDp).trans_eq (mul_comm _ _)

end Schauder
