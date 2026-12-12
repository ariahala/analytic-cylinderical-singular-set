import Schauder.Geometry.Link.Jets.LinkFirstFrameJetDescent
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open MeasureTheory Bundle
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A first frame component of a smooth normal jet is square integrable after weighting and restriction to its chart cell. -/
theorem LinkAtlas.memLp_weightedJetComponent_one (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (a : Fin 1 → Fin d) :
    MemLp (weightedJetComponent A (s := 1) u ⟨⟨1, by decide⟩, (i, a)⟩)
      2 (volume : Measure (Vec l)) := by
  classical
  obtain ⟨F, hF, hframe⟩ := A.exists_continuous_linkFrameJet_one hsphere u (a 0)
  have ha : a = fun _ => a 0 := by
    funext b
    rw [Fin.eq_zero b]
  let μ : Measure (Vec l) := volume
  let x := A.param i
  let S := A.integrationCell i
  let D (p : Vec l) := Real.sqrt (linkChartMetric x p).det
  let G (p : Vec l) := Real.sqrt (D p) • F (x p)
  have hS : MeasurableSet S := A.measurableSet_integrationCell i
  have hsub : S ⊆ x.source := fun _ hp => hp.1
  have hjet : weightedJetComponent A (s := 1) u ⟨⟨1, by decide⟩, (i, a)⟩ =
      S.indicator G := by
    funext p
    by_cases hp : p ∈ S
    · change S.indicator (fun q => Real.sqrt (D q) • linkFrameJet x u.val 1 a q) p =
        S.indicator G p
      simp only [Set.indicator_of_mem hp, G]
      rw [ha, hframe i p (hsub hp)]
    · change S.indicator (fun q => Real.sqrt (D q) • linkFrameJet x u.val 1 a q) p =
        S.indicator G p
      simp only [Set.indicator_of_notMem hp]
  rw [hjet]
  have hD : ContinuousOn D x.source := by
    apply Real.continuous_sqrt.comp_continuousOn
    intro p hp
    apply ContinuousAt.continuousWithinAt
    let g (q : Vec l) := linkChartMetric x q
    have hdf : ContinuousAt (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
      ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).continuousAt_fderiv
        (by norm_num)
    have hv (b : Fin l) : ContinuousAt (linkChartVector x b) p := by
      change ContinuousAt (fun q =>
        fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single b 1)) p
      exact hdf.clm_apply continuousAt_const
    have hg (b c : Fin l) : ContinuousAt (fun q => g q b c) p :=
      (hv b).inner (hv c)
    have hprod (σ : Equiv.Perm (Fin l)) (s : Finset (Fin l)) :
        ContinuousAt (fun q => ∏ j ∈ s, g q (σ j) j) p := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact continuousAt_const
      | insert j s hj ih =>
        simp only [Finset.prod_insert hj]
        exact (hg (σ j) j).mul ih
    let term (σ : Equiv.Perm (Fin l)) (q : Vec l) : ℝ :=
      Equiv.Perm.sign σ • ∏ j : Fin l, g q (σ j) j
    have hterm (σ : Equiv.Perm (Fin l)) : ContinuousAt (term σ) p := by
      have hsign : ContinuousAt (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
        continuousAt_const
      apply (hsign.mul (hprod σ Finset.univ)).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun q => by
        simp only [term, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
    have hsum (s : Finset (Equiv.Perm (Fin l))) :
        ContinuousAt (fun q => ∑ σ ∈ s, term σ q) p := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact continuousAt_const
      | insert σ s hσ ih =>
        simp only [Finset.sum_insert hσ]
        exact (hterm σ).add ih
    change ContinuousAt (fun q => (g q).det) p
    simp only [Matrix.det_apply]
    exact hsum Finset.univ
  have hx : ContinuousOn x x.source := fun p hp => (x.continuousAt hp).continuousWithinAt
  have hFx : ContinuousOn (fun p => F (x p)) x.source := hF.comp_continuousOn hx
  have hG : ContinuousOn G x.source := (Real.continuous_sqrt.comp_continuousOn hD).smul hFx
  have hGmeas : AEStronglyMeasurable G (μ.restrict S) :=
    (hG.mono hsub).aestronglyMeasurable hS
  have hmeas : AEStronglyMeasurable (S.indicator G) μ := by
    first
    | exact (aestronglyMeasurable_indicator_iff hS).2 hGmeas
    | exact hGmeas.indicator hS

  letI := A.chartedSpace
  letI := A.isManifold
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  letI : IsFiniteMeasure A.riemannianVolume := by
    letI : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
      ⟨A.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
      (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance

  -- Apply change of variables first on sets where the density is integrable
  -- by boundedness, then use continuity from below for both measures.
  let ν := μ.withDensity (fun p => ENNReal.ofReal (D p))
  let T (n : ℕ) :=
    (S ∩ {p | D p ≤ (n : ℝ)}) ∩ Metric.closedBall (0 : Vec l) (n : ℝ)
  have hTsub (n : ℕ) : T n ⊆ S := fun _ hp => hp.1.1
  have hDsub : Continuous (fun p : S => D p.val) :=
    continuousOn_iff_continuous_restrict.mp (hD.mono hsub)
  have hTm (n : ℕ) : MeasurableSet (T n) := by
    have hpre : MeasurableSet {p : S | D p.val ≤ (n : ℝ)} :=
      hDsub.measurable measurableSet_Iic
    have himage :
        (Subtype.val : S → Vec l) '' {p : S | D p.val ≤ (n : ℝ)} =
          S ∩ {p | D p ≤ (n : ℝ)} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, hq⟩
      · rintro ⟨hp, hpn⟩
        exact ⟨⟨p, hp⟩, hpn, rfl⟩
    have hemb := MeasurableEmbedding.subtype_coe hS
    have hm : MeasurableSet
        ((Subtype.val : S → Vec l) '' {p : S | D p.val ≤ (n : ℝ)}) := by
      first
      | exact hemb.measurableSet_image' hpre
      | exact hemb.measurableSet_image.mpr hpre
    rw [himage] at hm
    exact hm.inter Metric.isClosed_closedBall.measurableSet
  have hmono : Monotone T := by
    intro m n hmn p hp
    have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨⟨hp.1.1, hp.1.2.trans hcast⟩, Metric.closedBall_subset_closedBall hcast hp.2⟩
  have hUnion : (⋃ n, T n) = S := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hTsub
    · intro p hp
      obtain ⟨n, hn⟩ := exists_nat_gt (max (D p) ‖p‖)
      refine Set.mem_iUnion.mpr ⟨n, ⟨⟨hp, (le_max_left _ _).trans hn.le⟩, ?_⟩⟩
      exact Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact (le_max_right _ _).trans hn.le)
  have hν (n : ℕ) : ν (T n) = A.riemannianVolume (x '' T n) := by
    have hfinite : μ (T n) < ⊤ :=
      (measure_mono (show T n ⊆ Metric.closedBall (0 : Vec l) (n : ℝ) from
        fun _ hp => hp.2)).trans_lt (isCompact_closedBall (0 : Vec l) (n : ℝ)).measure_lt_top
    letI : IsFiniteMeasure (μ.restrict (T n)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    have hDi : Integrable D (μ.restrict (T n)) := by
      refine (integrable_const (n : ℝ)).mono' ?_ ?_
      · exact (hD.mono ((hTsub n).trans hsub)).aestronglyMeasurable (hTm n)
      · filter_upwards [ae_restrict_mem (hTm n)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hp.1.2
    have hvolume : ∫ p in T n, D p ∂μ = (A.riemannianVolume (x '' T n)).toReal := by
      symm
      simpa [x, D, μ, measureReal_def] using
        (A.setIntegral_riemannianVolume_param_image (i := i) (hTm n)
          ((hTsub n).trans hsub) (fun _ => (1 : ℝ)))
    have hnonneg : 0 ≤ᵐ[μ.restrict (T n)] D :=
      Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _
    calc
      ν (T n) = ∫⁻ p in T n, ENNReal.ofReal (D p) ∂μ := withDensity_apply _ (hTm n)
      _ = ENNReal.ofReal (∫ p in T n, D p ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hDi hnonneg).symm
      _ = A.riemannianVolume (x '' T n) := by
        rw [hvolume, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hImageMono : Monotone (fun n => x '' T n) :=
    fun _ _ hmn => Set.image_mono (hmono hmn)
  have hImageUnion : (⋃ n, x '' T n) = x '' S := by
    rw [← hUnion, Set.image_iUnion]
  have hνUnion : ν (⋃ n, T n) = ⨆ n, ν (T n) := by
    first
    | exact hmono.measure_iUnion
    | exact measure_iUnion_eq_iSup hmono.directed_le
    | exact measure_iUnion_eq_iSup hmono
  have hVolUnion : A.riemannianVolume (⋃ n, x '' T n) =
      ⨆ n, A.riemannianVolume (x '' T n) := by
    first
    | exact hImageMono.measure_iUnion
    | exact measure_iUnion_eq_iSup hImageMono.directed_le
    | exact measure_iUnion_eq_iSup hImageMono
  have hDensity : ν S = A.riemannianVolume (x '' S) := by
    calc
      ν S = ⨆ n, ν (T n) := hUnion ▸ hνUnion
      _ = ⨆ n, A.riemannianVolume (x '' T n) := by simp only [hν]
      _ = A.riemannianVolume (x '' S) := hImageUnion ▸ hVolUnion.symm
  have hDcell : Integrable D (μ.restrict S) := by
    refine ⟨(hD.mono hsub).aestronglyMeasurable hS, ?_⟩
    have hlt : (∫⁻ p in S, ENNReal.ofReal (D p) ∂μ) < ⊤ := by
      have heq : ν S = ∫⁻ p in S, ENNReal.ofReal (D p) ∂μ := withDensity_apply _ hS
      rw [← heq, hDensity]
      exact lt_top_iff_ne_top.mpr (measure_ne_top _ _)
    have hnorm (p : Vec l) : ‖D p‖ = D p := by
      have hp : 0 ≤ D p := Real.sqrt_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg hp]
    rw [hasFiniteIntegral_iff_norm]
    simpa only [hnorm] using hlt

  obtain ⟨θ, _, hθ⟩ := isCompact_univ.exists_isMaxOn
    (show (Set.univ : Set Γ).Nonempty from ⟨x 0, Set.mem_univ _⟩)
    (hF.norm.pow 2).continuousOn
  let M : ℝ := ‖F θ‖ ^ 2
  have hM (z : Γ) : ‖F z‖ ^ 2 ≤ M := hθ (Set.mem_univ z)
  have hsq : (fun p => ‖S.indicator G p‖ ^ 2) =
      S.indicator (fun p => D p * ‖F (x p)‖ ^ 2) := by
    funext p
    by_cases hp : p ∈ S
    · simp only [Set.indicator_of_mem hp]
      change ‖Real.sqrt (D p) • F (x p)‖ ^ 2 = D p * ‖F (x p)‖ ^ 2
      have hDp : 0 ≤ D p := Real.sqrt_nonneg _
      rw [norm_smul, mul_pow, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg (D p)), Real.sq_sqrt hDp]
    · simp [Set.indicator_of_notMem hp]
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  rw [hsq, integrable_indicator_iff hS]
  refine (hDcell.const_mul M).mono' ?_ ?_
  · exact ((hD.mul (hFx.norm.pow 2)).mono hsub).aestronglyMeasurable hS
  · filter_upwards with p
    have hDp : 0 ≤ D p := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hDp (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hM (x p)) hDp).trans_eq (mul_comm _ _)

end

end Schauder
