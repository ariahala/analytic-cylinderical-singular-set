import Schauder.Geometry.Link.Sobolev.LinkFirstWeightedFrameJetMemLp
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open MeasureTheory Bundle
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

private theorem continuousOn_chartDensity {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) :
    ContinuousOn (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      (A.param i).source := by
  classical
  apply Real.continuous_sqrt.comp_continuousOn
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let x := A.param i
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

private theorem integrable_chartDensity_integrationCell {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) :
    Integrable (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      ((volume : Measure (Vec l)).restrict (A.integrationCell i)) := by
  let μ : Measure (Vec l) := volume
  let x := A.param i
  let S := A.integrationCell i
  let D (p : Vec l) := Real.sqrt (linkChartMetric x p).det
  have hS : MeasurableSet S := A.measurableSet_integrationCell i
  have hsub : S ⊆ x.source := fun _ hp => hp.1
  have hD : ContinuousOn D x.source := continuousOn_chartDensity A i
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

  -- On these truncations the density is bounded and Lebesgue measure is finite.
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
  have hνUnion : ν (⋃ n, T n) = ⨆ n, ν (T n) := by
    first
    | exact hmono.measure_iUnion
    | exact measure_iUnion_eq_iSup hmono.directed_le
    | exact measure_iUnion_eq_iSup hmono
  have hmass : ν S ≤ A.riemannianVolume Set.univ := by
    rw [← hUnion, hνUnion]
    exact iSup_le fun n => (hν n).le.trans (measure_mono (Set.subset_univ _))
  change Integrable D (μ.restrict S)
  refine ⟨(hD.mono hsub).aestronglyMeasurable hS, ?_⟩
  have hlt : (∫⁻ p in S, ENNReal.ofReal (D p) ∂μ) < ⊤ := by
    rw [← withDensity_apply _ hS]
    exact hmass.trans_lt (lt_top_iff_ne_top.mpr (measure_ne_top _ _))
  have hnorm (p : Vec l) : ‖D p‖ = D p :=
    Real.norm_eq_abs (D p) |>.trans (abs_of_nonneg (Real.sqrt_nonneg _))
  rw [hasFiniteIntegral_iff_norm]
  simpa only [hnorm] using hlt

private theorem memLp_weightedJetComponent_zero {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (u : SmoothNormalSection A) (i : Fin A.count)
    (a : Fin 0 → Fin d) :
    MemLp (weightedJetComponent A (s := 1) u ⟨0, (i, a)⟩)
      2 (volume : Measure (Vec l)) := by
  let μ : Measure (Vec l) := volume
  let x := A.param i
  let S := A.integrationCell i
  let D (p : Vec l) := Real.sqrt (linkChartMetric x p).det
  let F (θ : Γ) := (u.val θ).val
  let G (p : Vec l) := Real.sqrt (D p) • F (x p)
  have hS : MeasurableSet S := A.measurableSet_integrationCell i
  have hsub : S ⊆ x.source := fun _ hp => hp.1
  have hframe (p : Vec l) : linkFrameJet x u.val 0 a p = F (x p) := by
    simp [linkFrameJet, linkChartJet, F]
  have hjet : weightedJetComponent A (s := 1) u ⟨0, (i, a)⟩ = S.indicator G := by
    funext p
    change S.indicator (fun q => Real.sqrt (D q) • linkFrameJet x u.val 0 a q) p =
      S.indicator G p
    by_cases hp : p ∈ S
    · simp only [Set.indicator_of_mem hp, hframe, G]
    · simp only [Set.indicator_of_notMem hp]
  rw [hjet]
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    obtain ⟨j, hj⟩ := A.covers θ
    apply ((A.param j).continuousAt_iff_continuousAt_comp_right hj).mpr
    exact ((u.property j 0).continuousOn _ ((A.param j).map_target hj)).continuousAt
      ((A.param j).open_source.mem_nhds ((A.param j).map_target hj))
  have hD : ContinuousOn D x.source := continuousOn_chartDensity A i
  have hx : ContinuousOn x x.source := fun p hp => (x.continuousAt hp).continuousWithinAt
  have hFx : ContinuousOn (fun p => F (x p)) x.source := hF.comp_continuousOn hx
  have hG : ContinuousOn G x.source := (Real.continuous_sqrt.comp_continuousOn hD).smul hFx
  have hGmeas : AEStronglyMeasurable G (μ.restrict S) :=
    (hG.mono hsub).aestronglyMeasurable hS
  have hmeas : AEStronglyMeasurable (S.indicator G) μ := by
    first
    | exact (aestronglyMeasurable_indicator_iff hS).2 hGmeas
    | exact hGmeas.indicator hS
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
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
    · simp only [Set.indicator_of_notMem hp, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hDcell : Integrable D (μ.restrict S) := integrable_chartDensity_integrationCell A i
  refine (memLp_two_iff_integrable_sq_norm hmeas).2 ?_
  rw [hsq, integrable_indicator_iff hS]
  refine (hDcell.const_mul M).mono' ?_ ?_
  · exact ((hD.mul (hFx.norm.pow 2)).mono hsub).aestronglyMeasurable hS
  · filter_upwards with p
    have hDp : 0 ≤ D p := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hDp (sq_nonneg _))]
    exact (mul_le_mul_of_nonneg_left (hM (x p)) hDp).trans_eq (mul_comm _ _)

theorem LinkAtlas.exists_smoothLinkJet_one {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) :
    ∃ v : LinkSobolev A 1, ∀ t : LinkJetIndex A 1,
      ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v.val t) p = weightedJetComponent A u t p := by
  have hmem (t : LinkJetIndex A 1) :
      MemLp (weightedJetComponent A u t) 2 (volume : Measure (Vec l)) := by
    rcases t with ⟨j, i, a⟩
    have hj : j = 0 ∨ j = ⟨1, by decide⟩ := by
      have hlt := j.isLt
      have hval : j.val = 0 ∨ j.val = 1 := by omega
      rcases hval with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases hj with h | h
    · subst j
      exact memLp_weightedJetComponent_zero A u i a
    · subst j
      exact A.memLp_weightedJetComponent_one hsphere u i a
  let w : LinkJetL2 A 1 :=
    WithLp.toLp 2 (fun t => (hmem t).toLp (weightedJetComponent A u t))
  have hw (t : LinkJetIndex A 1) :
      ∀ᵐ p ∂(volume : Measure (Vec l)), (w t) p = weightedJetComponent A u t p := by
    change ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((hmem t).toLp (weightedJetComponent A u t)) p = weightedJetComponent A u t p
    exact (hmem t).coeFn_toLp
  have hsmooth : w ∈ smoothLinkJets A 1 := ⟨u, hw⟩
  have hclosed : w ∈ linkSobolevSubspace A 1 :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span hsmooth)
  exact ⟨⟨w, hclosed⟩, hw⟩

end

end Schauder
