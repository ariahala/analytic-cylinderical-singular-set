import Schauder.Geometry.Link.Jets.LinkFirstFrameJetDescent
import Schauder.Geometry.Link.Jets.LinkJetNormIdentity
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open MeasureTheory Bundle
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

private theorem continuousOn_firstFrameChartDensity {l d : ℕ}
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count) :
    ContinuousOn (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      (A.param i).source := by
  classical
  apply Real.continuous_sqrt.comp_continuousOn
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hD : ContinuousAt (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
    ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).continuousAt_fderiv
      (by norm_num)
  have hv (b : Fin l) : ContinuousAt (linkChartVector x b) p := by
    change ContinuousAt (fun q =>
      fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single b 1)) p
    exact hD.clm_apply continuousAt_const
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

/-- Compare the chart integral with the target integral on bounded truncations,
so that the real-valued change of variables is applied to integrable densities. -/
private theorem lintegral_firstFrameDensity_source_le {l d : ℕ}
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count)
    (f : Γ → ℝ) (hf : Continuous f) (hf₀ : ∀ θ, 0 ≤ f θ)
    (hfi : Integrable f A.riemannianVolume) :
    (∫⁻ p in (A.param i).source,
      ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p))) ≤
      ENNReal.ofReal (∫ θ in (A.param i).target, f θ ∂A.riemannianVolume) := by
  let μ : Measure (Vec l) := volume
  let x := A.param i
  let G (p : Vec l) := Real.sqrt (linkChartMetric x p).det * f (x p)
  have hG₀ (p : Vec l) : 0 ≤ G p := mul_nonneg (Real.sqrt_nonneg _) (hf₀ (x p))
  have hx : ContinuousOn x x.source := fun p hp => (x.continuousAt hp).continuousWithinAt
  have hG : ContinuousOn G x.source :=
    (continuousOn_firstFrameChartDensity A i).mul (hf.comp_continuousOn hx)
  let T (n : ℕ) :=
    (x.source ∩ {p | G p ≤ (n : ℝ)}) ∩ Metric.closedBall (0 : Vec l) (n : ℝ)
  have hTsub (n : ℕ) : T n ⊆ x.source := fun _ hp => hp.1.1
  have hTm (n : ℕ) : MeasurableSet (T n) := by
    have hpre : MeasurableSet {p : x.source | G p.val ≤ (n : ℝ)} :=
      (continuousOn_iff_continuous_restrict.mp hG).measurable measurableSet_Iic
    have himage :
        (Subtype.val : x.source → Vec l) '' {p : x.source | G p.val ≤ (n : ℝ)} =
          x.source ∩ {p | G p ≤ (n : ℝ)} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, hq⟩
      · rintro ⟨hp, hpn⟩
        exact ⟨⟨p, hp⟩, hpn, rfl⟩
    have hemb := MeasurableEmbedding.subtype_coe x.open_source.measurableSet
    have hm : MeasurableSet
        ((Subtype.val : x.source → Vec l) '' {p : x.source | G p.val ≤ (n : ℝ)}) := by
      first
      | exact hemb.measurableSet_image' hpre
      | exact hemb.measurableSet_image.mpr hpre
    rw [himage] at hm
    exact hm.inter Metric.isClosed_closedBall.measurableSet
  have hmono : Monotone T := by
    intro m n hmn p hp
    have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact ⟨⟨hp.1.1, hp.1.2.trans hcast⟩, Metric.closedBall_subset_closedBall hcast hp.2⟩
  have hUnion : (⋃ n, T n) = x.source := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset hTsub
    · intro p hp
      obtain ⟨n, hn⟩ := exists_nat_gt (max (G p) ‖p‖)
      refine Set.mem_iUnion.mpr ⟨n, ⟨⟨hp, (le_max_left _ _).trans hn.le⟩, ?_⟩⟩
      exact Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact (le_max_right _ _).trans hn.le)
  let ν := μ.withDensity (fun p => ENNReal.ofReal (G p))
  have htrunc (n : ℕ) :
      ν (T n) ≤ ENNReal.ofReal (∫ θ in x.target, f θ ∂A.riemannianVolume) := by
    have hfinite : μ (T n) < ⊤ :=
      (measure_mono (show T n ⊆ Metric.closedBall (0 : Vec l) (n : ℝ) from
        fun _ hp => hp.2)).trans_lt (isCompact_closedBall (0 : Vec l) (n : ℝ)).measure_lt_top
    letI : IsFiniteMeasure (μ.restrict (T n)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    have hGi : Integrable G (μ.restrict (T n)) := by
      refine (integrable_const (n : ℝ)).mono' ?_ ?_
      · exact (hG.mono (hTsub n)).aestronglyMeasurable (hTm n)
      · filter_upwards [ae_restrict_mem (hTm n)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ p)]
        exact hp.1.2
    have hsub : x '' T n ⊆ x.target := by
      rintro _ ⟨p, hp, rfl⟩
      exact x.map_source (hTsub n hp)
    calc
      ν (T n) = ∫⁻ p in T n, ENNReal.ofReal (G p) ∂μ := withDensity_apply _ (hTm n)
      _ = ENNReal.ofReal (∫ p in T n, G p ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall hG₀)).symm
      _ = ENNReal.ofReal (∫ θ in x '' T n, f θ ∂A.riemannianVolume) :=
        congrArg ENNReal.ofReal
          (A.setIntegral_riemannianVolume_param_image (i := i) (hTm n) (hTsub n) f).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (setIntegral_mono_set hfi.integrableOn
        (Filter.Eventually.of_forall hf₀) (Filter.Eventually.of_forall hsub))
  have hνUnion : ν (⋃ n, T n) = ⨆ n, ν (T n) := hmono.measure_iUnion
  change (∫⁻ p in x.source, ENNReal.ofReal (G p) ∂μ) ≤ _
  rw [← withDensity_apply _ x.open_source.measurableSet, ← hUnion, hνUnion]
  exact iSup_le htrunc

set_option maxHeartbeats 800000 in
/-- The full source of one chart sees no more first-frame energy than the
represented global jet, even where another chart supplies the integration cell. -/
theorem LinkAtlas.lintegral_firstFrameJet_chartSource_le {l d : ℕ}
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (v : LinkJetL2 A 1)
    (hv : ∀ t : LinkJetIndex A 1, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p)
    (i : Fin A.count) (a : Fin 1 → Fin d) :
    (∫⁻ p in (A.param i).source,
      ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
        ‖linkFrameJet (A.param i) u.val 1 a p‖ ^ 2) ∂(volume : Measure (Vec l))) ≤
      ENNReal.ofReal (‖v‖ ^ 2) := by
  classical
  have ha : a = fun _ => a 0 := funext fun b => congrArg a (Fin.eq_zero b)
  obtain ⟨F, hFcont, hF⟩ := A.exists_continuous_linkFrameJet_one hsphere u (a 0)
  rw [← ha] at hF
  let f (θ : Γ) : ℝ := ‖F θ‖ ^ 2
  have hf : Continuous f := hFcont.norm.pow 2
  have hf₀ (θ : Γ) : 0 ≤ f θ := sq_nonneg _
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  letI := A.chartedSpace
  letI := A.isManifold
  letI : Bundle.RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  letI : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  have hfi : Integrable f A.riemannianVolume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

  let C (j : Fin A.count) := (A.param j) '' A.integrationCell j
  have hC (j : Fin A.count) (θ : Γ) :
      θ ∈ C j ↔ θ ∈ (A.param j).target ∧
        ∀ k : Fin A.count, k < j → θ ∉ (A.param k).target := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(A.param j).map_source hp.1, hp.2⟩
    · rintro ⟨hθ, hprev⟩
      have heq := (A.param j).right_inv hθ
      refine ⟨(A.param j).symm θ, ⟨(A.param j).map_target hθ, ?_⟩, heq⟩
      simpa only [heq] using hprev
  have hCm (j : Fin A.count) : MeasurableSet (C j) := by
    have heq : C j = (A.param j).target \
        ⋃ k : {k : Fin A.count // k < j}, (A.param k.val).target := by
      ext θ
      rw [hC]
      simp only [Set.mem_sdiff, Set.mem_iUnion]
      exact and_congr_right fun _ => ⟨fun h ⟨k, hk⟩ => h k.val k.property hk,
        fun h k hk hθ => h ⟨⟨k, hk⟩, hθ⟩⟩
    rw [heq]
    exact (A.param j).open_target.measurableSet.diff
      (isOpen_iUnion fun k : {k : Fin A.count // k < j} =>
        (A.param k.val).open_target).measurableSet
  have hcover : (⋃ j, C j) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro θ
    let S := Finset.univ.filter fun j : Fin A.count => θ ∈ (A.param j).target
    have hS : S.Nonempty := by
      obtain ⟨j, hj⟩ := A.covers θ
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    let j := S.min' hS
    refine Set.mem_iUnion.mpr ⟨j, (hC j θ).mpr ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp (S.min'_mem hS)).2
    · intro k hk hθ
      exact hk.not_ge (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩))
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro θ hj hk
    have hj' := (hC j θ).mp hj
    have hk' := (hC k θ).mp hk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact hk'.2 j h hj'.1
    · exact hj'.2 k h hk'.1

  let j₁ : Fin (1 + 1) := ⟨1, by decide⟩
  let t (j : Fin A.count) : LinkJetIndex A 1 := ⟨j₁, j, a⟩
  have hcell (j : Fin A.count) :
      ‖v (t j)‖ ^ 2 = ∫ θ in C j, f θ ∂A.riemannianVolume := by
    have hS := A.measurableSet_integrationCell j
    change ‖v (t j)‖ ^ 2 =
      ∫ θ in (A.param j) '' A.integrationCell j, f θ ∂A.riemannianVolume
    rw [A.setIntegral_riemannianVolume_param_image hS (fun _ hp => hp.1)]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    have heq : (fun p => ‖(v (t j)) p‖ ^ 2) =ᵐ[volume]
        (A.integrationCell j).indicator (fun p =>
          Real.sqrt (linkChartMetric (A.param j) p).det * f ((A.param j) p)) := by
      filter_upwards [hv (t j)] with p hp
      rw [hp]
      change ‖(A.integrationCell j).indicator (fun q =>
        Real.sqrt (Real.sqrt (linkChartMetric (A.param j) q).det) •
          linkFrameJet (A.param j) u.val 1 a q) p‖ ^ 2 = _
      by_cases hmem : p ∈ A.integrationCell j
      · simp only [Set.indicator_of_mem hmem, ← hF j p hmem.1, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (Real.sqrt_nonneg _), f]
      · simp only [Set.indicator_of_notMem hmem, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (integral_congr_ae heq).trans (integral_indicator hS)
  have ht : Function.Injective t := by
    intro j k hjk
    exact congrArg (fun q : LinkJetIndex A 1 => q.2.1) hjk
  let E (q : LinkJetIndex A 1) : ℝ := ‖v q‖ ^ 2
  have hnorm : ‖v‖ ^ 2 = ∑ q, E q := PiLp.norm_sq_eq_of_L2 _ v
  have hsum : (∑ j, ‖v (t j)‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    change (∑ j, E (t j)) ≤ ‖v‖ ^ 2
    calc
      (∑ j, E (t j)) = ∑ q ∈ Finset.univ.image t, E q := by
        symm
        exact Finset.sum_image (fun j _ k _ hjk => ht hjk)
      _ ≤ ∑ q, E q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun q _ _ => sq_nonneg ‖v q‖)
      _ = ‖v‖ ^ 2 := hnorm.symm
  have hfull : (∫ θ, f θ ∂A.riemannianVolume) = ∑ j, ‖v (t j)‖ ^ 2 := by
    calc
      (∫ θ, f θ ∂A.riemannianVolume) =
          ∑ j, ∫ θ in C j, f θ ∂A.riemannianVolume := by
        rw [← integral_iUnion_fintype hCm hdisj (fun _ => hfi.integrableOn),
          hcover, setIntegral_univ]
      _ = ∑ j, ‖v (t j)‖ ^ 2 :=
        Finset.sum_congr rfl (fun j _ => (hcell j).symm)
  have htarget :
      (∫ θ in (A.param i).target, f θ ∂A.riemannianVolume) ≤
        ∫ θ, f θ ∂A.riemannianVolume := by
    calc
      _ ≤ ∫ θ in Set.univ, f θ ∂A.riemannianVolume :=
        setIntegral_mono_set hfi.integrableOn (Filter.Eventually.of_forall hf₀)
          (Filter.Eventually.of_forall (Set.subset_univ (A.param i).target))
      _ = _ := setIntegral_univ
  have hsource :
      (∫⁻ p in (A.param i).source,
        ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
          ‖linkFrameJet (A.param i) u.val 1 a p‖ ^ 2) ∂(volume : Measure (Vec l))) =
      ∫⁻ p in (A.param i).source,
        ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l)))
      (A.param i).open_source.measurableSet] with p hp
    rw [← hF i p hp]
  rw [hsource]
  exact (lintegral_firstFrameDensity_source_le A i f hf hf₀ hfi).trans
    (ENNReal.ofReal_le_ofReal (htarget.trans (hfull.le.trans hsum)))

end

end Schauder
