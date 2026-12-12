import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetDescent
import Schauder.Geometry.Link.Sobolev.LinkFrameComponentNormPushforward
import Schauder.Geometry.Link.Sobolev.LinkSmoothJetNormPushforward
import Schauder.Geometry.Link.Sobolev.LinkFirstFrameJetChartSourceL2

namespace Schauder

open MeasureTheory Bundle
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

private theorem continuousOn_allOrderFrameChartDensity {l d : ℕ}
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count) :
    ContinuousOn (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      (A.param i).source := by
  classical
  apply Real.continuous_sqrt.comp_continuousOn
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hd : ContinuousAt (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
    ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).continuousAt_fderiv
      (by norm_num)
  have hv (b : Fin l) : ContinuousAt (linkChartVector x b) p := by
    change ContinuousAt (fun q =>
      fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single b 1)) p
    exact hd.clm_apply continuousAt_const
  have hg (b c : Fin l) : ContinuousAt (fun q => g q b c) p :=
    (hv b).inner (hv c)
  have hprod (σ : Equiv.Perm (Fin l)) (I : Finset (Fin l)) :
      ContinuousAt (fun q => ∏ b ∈ I, g q (σ b) b) p := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuousAt_const
    | insert b I hb ih =>
      simp only [Finset.prod_insert hb]
      exact (hg (σ b) b).mul ih
  let term (σ : Equiv.Perm (Fin l)) (q : Vec l) : ℝ :=
    Equiv.Perm.sign σ • ∏ b : Fin l, g q (σ b) b
  have hterm (σ : Equiv.Perm (Fin l)) : ContinuousAt (term σ) p := by
    have hsign : ContinuousAt (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
      continuousAt_const
    apply (hsign.mul (hprod σ Finset.univ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q => by
      simp only [term, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
  have hsum (I : Finset (Equiv.Perm (Fin l))) :
      ContinuousAt (fun q => ∑ σ ∈ I, term σ q) p := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousAt_const
    | insert σ I hσ ih =>
      simp only [Finset.sum_insert hσ]
      exact (hterm σ).add ih
  change ContinuousAt (fun q => (g q).det) p
  simp only [Matrix.det_apply]
  exact hsum Finset.univ

private theorem measurableSet_allOrderFrameChartImage {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) {S : Set (Vec l)}
    (hS : MeasurableSet S) (hsub : S ⊆ (A.param i).source) :
    MeasurableSet ((A.param i) '' S) := by
  let x := A.param i
  have hx : ContinuousOn (fun θ : Γ => x.symm θ) x.target :=
    fun θ hθ => (x.continuousAt_symm hθ).continuousWithinAt
  have hpre : MeasurableSet {θ : x.target | x.symm θ.val ∈ S} :=
    (continuousOn_iff_continuous_restrict.mp hx).measurable hS
  have himage :
      (Subtype.val : x.target → Γ) '' {θ : x.target | x.symm θ.val ∈ S} = x '' S := by
    ext θ
    constructor
    · rintro ⟨η, hη, rfl⟩
      exact ⟨x.symm η.val, hη, x.right_inv η.property⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨⟨x p, x.map_source (hsub hp)⟩, ?_, rfl⟩
      change x.symm (x p) ∈ S
      rw [x.left_inv (hsub hp)]
      exact hp
  rw [← himage]
  have hemb := MeasurableEmbedding.subtype_coe x.open_target.measurableSet
  first
  | exact hemb.measurableSet_image' hpre
  | exact hemb.measurableSet_image.mpr hpre

set_option maxHeartbeats 800000 in
/-- Apply real-valued change of variables on bounded truncations, then pass to
the full measurable chart piece using continuity from below. -/
private theorem lintegral_allOrderFrameDensity_eq {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) {S : Set (Vec l)}
    (hS : MeasurableSet S) (hsub : S ⊆ (A.param i).source)
    (f : Γ → ℝ) (hf : Continuous f) (hf₀ : ∀ θ, 0 ≤ f θ)
    (hfi : Integrable f A.riemannianVolume) :
    (∫⁻ p in S,
      ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p))
        ∂(volume : Measure (Vec l))) =
      ∫⁻ θ in (A.param i) '' S, ENNReal.ofReal (f θ) ∂A.riemannianVolume := by
  let μ : Measure (Vec l) := volume
  let x := A.param i
  let G (p : Vec l) := Real.sqrt (linkChartMetric x p).det * f (x p)
  have hG₀ (p : Vec l) : 0 ≤ G p := mul_nonneg (Real.sqrt_nonneg _) (hf₀ (x p))
  have hx : ContinuousOn x x.source := fun p hp => (x.continuousAt hp).continuousWithinAt
  have hG : ContinuousOn G S :=
    ((continuousOn_allOrderFrameChartDensity A i).mul (hf.comp_continuousOn hx)).mono hsub
  let T (n : ℕ) :=
    (S ∩ {p | G p ≤ (n : ℝ)}) ∩ Metric.closedBall (0 : Vec l) (n : ℝ)
  have hTS (n : ℕ) : T n ⊆ S := fun _ hp => hp.1.1
  have hTm (n : ℕ) : MeasurableSet (T n) := by
    have hpre : MeasurableSet {p : S | G p.val ≤ (n : ℝ)} :=
      (continuousOn_iff_continuous_restrict.mp hG).measurable measurableSet_Iic
    have himage :
        (Subtype.val : S → Vec l) '' {p : S | G p.val ≤ (n : ℝ)} =
          S ∩ {p | G p ≤ (n : ℝ)} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, hq⟩
      · rintro ⟨hp, hpn⟩
        exact ⟨⟨p, hp⟩, hpn, rfl⟩
    have hemb := MeasurableEmbedding.subtype_coe hS
    have hm : MeasurableSet
        ((Subtype.val : S → Vec l) '' {p : S | G p.val ≤ (n : ℝ)}) := by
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
    · exact Set.iUnion_subset hTS
    · intro p hp
      obtain ⟨n, hn⟩ := exists_nat_gt (max (G p) ‖p‖)
      refine Set.mem_iUnion.mpr ⟨n, ⟨⟨hp, (le_max_left _ _).trans hn.le⟩, ?_⟩⟩
      exact Metric.mem_closedBall.mpr (by
        rw [dist_zero_right]
        exact (le_max_right _ _).trans hn.le)
  have himono : Monotone (fun n => x '' T n) :=
    fun _ _ hmn => Set.image_mono (hmono hmn)
  have hiUnion : (⋃ n, x '' T n) = x '' S := by
    rw [← Set.image_iUnion, hUnion]
  let ν := μ.withDensity (fun p => ENNReal.ofReal (G p))
  let νLink := A.riemannianVolume.withDensity (fun θ => ENNReal.ofReal (f θ))
  have htrunc (n : ℕ) : ν (T n) = νLink (x '' T n) := by
    have hfinite : μ (T n) < ⊤ :=
      (measure_mono (show T n ⊆ Metric.closedBall (0 : Vec l) (n : ℝ) from
        fun _ hp => hp.2)).trans_lt (isCompact_closedBall (0 : Vec l) (n : ℝ)).measure_lt_top
    letI : IsFiniteMeasure (μ.restrict (T n)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    have hGi : Integrable G (μ.restrict (T n)) := by
      refine (integrable_const (n : ℝ)).mono' ?_ ?_
      · exact (hG.mono (hTS n)).aestronglyMeasurable (hTm n)
      · filter_upwards [ae_restrict_mem (hTm n)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (hG₀ p)]
        exact hp.1.2
    have hTsub : T n ⊆ x.source := fun p hp => hsub (hTS n hp)
    calc
      ν (T n) = ∫⁻ p in T n, ENNReal.ofReal (G p) ∂μ := withDensity_apply _ (hTm n)
      _ = ENNReal.ofReal (∫ p in T n, G p ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall hG₀)).symm
      _ = ENNReal.ofReal (∫ θ in x '' T n, f θ ∂A.riemannianVolume) :=
        congrArg ENNReal.ofReal
          (A.setIntegral_riemannianVolume_param_image (i := i) (hTm n) hTsub f).symm
      _ = ∫⁻ θ in x '' T n, ENNReal.ofReal (f θ) ∂A.riemannianVolume :=
        ofReal_integral_eq_lintegral_ofReal hfi.integrableOn (Filter.Eventually.of_forall hf₀)
      _ = νLink (x '' T n) :=
        (withDensity_apply _ (measurableSet_allOrderFrameChartImage A i (hTm n) hTsub)).symm
  have hνUnion : ν (⋃ n, T n) = ⨆ n, ν (T n) := hmono.measure_iUnion
  have hνLinkUnion : νLink (⋃ n, x '' T n) = ⨆ n, νLink (x '' T n) :=
    himono.measure_iUnion
  change (∫⁻ p in S, ENNReal.ofReal (G p) ∂μ) =
    ∫⁻ θ in x '' S, ENNReal.ofReal (f θ) ∂A.riemannianVolume
  rw [← withDensity_apply _ hS,
    ← withDensity_apply _ (measurableSet_allOrderFrameChartImage A i hS hsub)]
  change ν S = νLink (x '' S)
  calc
    ν S = ν (⋃ n, T n) := congrArg (fun U => ν U) hUnion.symm
    _ = ⨆ n, ν (T n) := hνUnion
    _ = ⨆ n, νLink (x '' T n) := congrArg iSup (funext htrunc)
    _ = νLink (⋃ n, x '' T n) := hνLinkUnion.symm
    _ = νLink (x '' S) := congrArg (fun U => νLink U) hiUnion

set_option maxHeartbeats 800000 in
/-- The cell pushforward integral of a nonnegative continuous function is its
Riemannian integral, expressed in `ℝ≥0∞`. -/
theorem lintegral_allOrderFramePushforward_eq {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (f : Γ → ℝ) (hf : Continuous f) (hf₀ : ∀ θ, 0 ≤ f θ)
    (hfi : Integrable f A.riemannianVolume) :
    (∫⁻ θ, ENNReal.ofReal (f θ) ∂(∑ i : Fin A.count,
      Measure.map (fun p : Vec l => (A.param i) p)
        (((volume : Measure (Vec l)).restrict (A.integrationCell i)).withDensity
          (fun p => ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det))))) =
      ENNReal.ofReal (∫ θ, f θ ∂A.riemannianVolume) := by
  classical
  let G (θ : Γ) := ENNReal.ofReal (f θ)
  let C (i : Fin A.count) := (A.param i) '' A.integrationCell i
  let H (i : Fin A.count) := ∫ θ in C i, f θ ∂A.riemannianVolume
  let ν (i : Fin A.count) : Measure Γ :=
    Measure.map (fun p : Vec l => (A.param i) p)
      (((volume : Measure (Vec l)).restrict (A.integrationCell i)).withDensity
        (fun p => ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det)))
  have hG : Measurable G := ENNReal.measurable_ofReal.comp hf.measurable
  have hC (i : Fin A.count) (θ : Γ) :
      θ ∈ C i ↔ θ ∈ (A.param i).target ∧
        ∀ k : Fin A.count, k < i → θ ∉ (A.param k).target := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(A.param i).map_source hp.1, hp.2⟩
    · rintro ⟨hθ, hprev⟩
      have heq := (A.param i).right_inv hθ
      refine ⟨(A.param i).symm θ, ⟨(A.param i).map_target hθ, ?_⟩, heq⟩
      simpa only [heq] using hprev
  have hCm (i : Fin A.count) : MeasurableSet (C i) :=
    measurableSet_allOrderFrameChartImage A i (A.measurableSet_integrationCell i)
      (fun _ hp => hp.1)
  have hcover : (⋃ i, C i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro θ
    let I := Finset.univ.filter fun i : Fin A.count => θ ∈ (A.param i).target
    have hI : I.Nonempty := by
      obtain ⟨i, hi⟩ := A.covers θ
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := I.min' hI
    refine Set.mem_iUnion.mpr ⟨i, (hC i θ).mpr ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp (I.min'_mem hI)).2
    · intro k hk hθ
      exact hk.not_ge (I.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩))
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro θ hi hk
    have hi' := (hC i θ).mp hi
    have hk' := (hC k θ).mp hk
    rcases lt_or_gt_of_ne hik with h | h
    · exact hk'.2 i h hi'.1
    · exact hi'.2 k h hk'.1
  have hcell (i : Fin A.count) : (∫⁻ θ, G θ ∂ν i) = ENNReal.ofReal (H i) := by
    let x := A.param i
    let S := A.integrationCell i
    let ρ := (volume : Measure (Vec l)).restrict S
    let D (p : Vec l) := Real.sqrt (linkChartMetric x p).det
    let w (p : Vec l) := ENNReal.ofReal (D p)
    have hS : MeasurableSet S := A.measurableSet_integrationCell i
    have hsub : S ⊆ x.source := fun _ hp => hp.1
    have hw : AEMeasurable w ρ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (((continuousOn_allOrderFrameChartDensity A i).mono hsub).aestronglyMeasurable hS
          |>.aemeasurable)
    have hxOn : ContinuousOn (fun p : Vec l => x p) x.source :=
      fun p hp => (x.continuousAt hp).continuousWithinAt
    have hx : AEMeasurable (fun p : Vec l => x p) ρ :=
      ((hxOn.mono hsub).aestronglyMeasurable hS).aemeasurable
    have hx' : AEMeasurable (fun p : Vec l => x p) (ρ.withDensity w) :=
      hx.mono_ac (withDensity_absolutelyContinuous _ _)
    have hGx : AEMeasurable (fun p : Vec l => G (x p)) ρ := hG.comp_aemeasurable hx
    have hGx' : AEMeasurable (fun p : Vec l => G (x p)) (ρ.withDensity w) :=
      hG.comp_aemeasurable hx'
    have hdensity :
        (∫⁻ p, G (x p) ∂(ρ.withDensity w)) = ∫⁻ p, w p * G (x p) ∂ρ := by
      first
      | apply lintegral_withDensity_eq_lintegral_mul₀ <;> assumption
      | apply lintegral_withDensity_eq_lintegral_mul₀' <;> assumption
      | have heq : ρ.withDensity (hw.mk w) = ρ.withDensity w :=
          withDensity_congr_ae hw.ae_eq_mk.symm
        rw [← heq]
        have hGx'' : AEMeasurable (fun p : Vec l => G (x p)) (ρ.withDensity (hw.mk w)) :=
          heq.symm ▸ hGx'
        calc
          (∫⁻ p, G (x p) ∂(ρ.withDensity (hw.mk w))) =
              ∫⁻ p, hw.mk w p * G (x p) ∂ρ := by
            have hwm := hw.measurable_mk
            apply lintegral_withDensity_eq_lintegral_mul <;> assumption
          _ = _ := lintegral_congr_ae (hw.ae_eq_mk.symm.mono fun p hp =>
            congrArg (fun z => z * G (x p)) hp)
    change (∫⁻ θ, G θ ∂Measure.map (fun p : Vec l => x p) (ρ.withDensity w)) = _
    calc
      _ = ∫⁻ p, G (x p) ∂(ρ.withDensity w) := lintegral_map' hG.aemeasurable hx'
      _ = ∫⁻ p, w p * G (x p) ∂ρ := hdensity
      _ = ∫⁻ p, ENNReal.ofReal (D p * f (x p)) ∂ρ := by
        apply lintegral_congr
        intro p
        exact (ENNReal.ofReal_mul (Real.sqrt_nonneg _)).symm
      _ = ∫⁻ θ in C i, G θ ∂A.riemannianVolume :=
        lintegral_allOrderFrameDensity_eq A i hS hsub f hf hf₀ hfi
      _ = ENNReal.ofReal (H i) :=
        (ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
          (Filter.Eventually.of_forall hf₀)).symm
  have hsum (I : Finset (Fin A.count)) :
      (∫⁻ θ, G θ ∂(∑ i ∈ I, ν i)) = ∑ i ∈ I, ∫⁻ θ, G θ ∂ν i := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, lintegral_zero_measure]
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, lintegral_add_measure, ih]
  have hH (i : Fin A.count) : 0 ≤ H i :=
    integral_nonneg (fun θ => hf₀ θ)
  have hofReal (I : Finset (Fin A.count)) :
      ENNReal.ofReal (∑ i ∈ I, H i) = ∑ i ∈ I, ENNReal.ofReal (H i) := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, ENNReal.ofReal_zero]
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi,
        ENNReal.ofReal_add (hH i) (Finset.sum_nonneg fun k _ => hH k), ih]
  have hpartition : (∫ θ, f θ ∂A.riemannianVolume) = ∑ i, H i := by
    change (∫ θ, f θ ∂A.riemannianVolume) =
      ∑ i, ∫ θ in C i, f θ ∂A.riemannianVolume
    rw [← integral_iUnion_fintype hCm hdisj (fun _ => hfi.integrableOn), hcover,
      setIntegral_univ]
  change (∫⁻ θ, G θ ∂(∑ i : Fin A.count, ν i)) = _
  calc
    _ = ∑ i : Fin A.count, ∫⁻ θ, G θ ∂ν i := hsum Finset.univ
    _ = ∑ i : Fin A.count, ENNReal.ofReal (H i) :=
      Finset.sum_congr rfl fun i _ => hcell i
    _ = ENNReal.ofReal (∑ i : Fin A.count, H i) := (hofReal Finset.univ).symm
    _ = _ := congrArg ENNReal.ofReal hpartition.symm

set_option maxHeartbeats 800000 in
theorem LinkAtlas.lintegral_frameJet_chartSource_le {l d s j : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p)
    (hj : j ≤ s) (i : Fin A.count) (a : Fin j → Fin d) :
    (∫⁻ p in (A.param i).source,
      ENNReal.ofReal (‖linkFrameJet (A.param i) u.val j a p‖ ^ 2 *
        Real.sqrt (linkChartMetric (A.param i) p).det)
        ∂(volume : Measure (Vec l))) ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
  classical
  obtain ⟨F, hFcont, hF⟩ := A.exists_continuous_linkFrameJet_all_orders hsphere u j a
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
  have hsource :
      (∫⁻ p in (A.param i).source,
        ENNReal.ofReal (‖linkFrameJet (A.param i) u.val j a p‖ ^ 2 *
          Real.sqrt (linkChartMetric (A.param i) p).det) ∂(volume : Measure (Vec l))) =
      ∫⁻ θ in (A.param i) '' (A.param i).source, ENNReal.ofReal (f θ)
        ∂A.riemannianVolume := by
    calc
      _ = ∫⁻ p in (A.param i).source,
          ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
            f ((A.param i) p)) ∂(volume : Measure (Vec l)) := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l)))
          (A.param i).open_source.measurableSet] with p hp
        rw [← hF i p hp, mul_comm]
      _ = _ := lintegral_allOrderFrameDensity_eq A i
        (A.param i).open_source.measurableSet (fun _ hp => hp) f hf hf₀ hfi
  have htarget :
      (∫ θ in (A.param i) '' (A.param i).source, f θ ∂A.riemannianVolume) ≤
        ∫ θ, f θ ∂A.riemannianVolume := by
    calc
      _ ≤ ∫ θ in Set.univ, f θ ∂A.riemannianVolume :=
        setIntegral_mono_set hfi.integrableOn (Filter.Eventually.of_forall hf₀)
          (Filter.Eventually.of_forall (Set.subset_univ _))
      _ = _ := setIntegral_univ
  let k : Fin (s + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let μ : Measure Γ := ∑ m : Fin A.count,
    Measure.map (fun p : Vec l => (A.param m) p)
      (((volume : Measure (Vec l)).restrict (A.integrationCell m)).withDensity
        (fun p => ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param m) p).det)))
  have hpush : (∫⁻ θ, ENNReal.ofReal (f θ) ∂μ) =
      ENNReal.ofReal (∫ θ, f θ ∂A.riemannianVolume) :=
    lintegral_allOrderFramePushforward_eq A f hf hf₀ hfi
  have hcomponent :
      (∑ m : Fin A.count, ENNReal.ofReal (‖v ⟨k, (m, a)⟩‖ ^ 2)) =
        ∫⁻ θ, ENNReal.ofReal (f θ) ∂μ :=
    A.sum_sq_frameJet_component_eq_lintegral_pushforward u v hv k a F hFcont hF
  obtain ⟨B, hBcont, hB, hnorm⟩ :=
    A.exists_norm_sq_smoothLinkJet_eq_lintegral_pushforward hsphere u v hv
  have hmatch : F = B k a := by
    funext θ
    obtain ⟨m, hm⟩ := A.covers θ
    have hp := (A.param m).map_target hm
    have h₁ := hF m ((A.param m).symm θ) hp
    have h₂ := hB k a m ((A.param m).symm θ) hp
    rw [(A.param m).right_inv hm] at h₁ h₂
    exact h₁.trans h₂.symm
  let E (r : Fin (s + 1)) (b : Fin r.val → Fin d) : ℝ≥0∞ :=
    ∫⁻ θ, ENNReal.ofReal (‖B r b θ‖ ^ 2) ∂μ
  have hselected :
      (∑ m : Fin A.count, ENNReal.ofReal (‖v ⟨k, (m, a)⟩‖ ^ 2)) = E k a :=
    hcomponent.trans
      (congrArg (fun H : Γ → Vec d => ∫⁻ θ, ENNReal.ofReal (‖H θ‖ ^ 2) ∂μ) hmatch)
  have hsingle : E k a ≤ ∑ b : Fin k.val → Fin d, E k b :=
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ a)
  have horder : (∑ b : Fin k.val → Fin d, E k b) ≤
      ∑ r : Fin (s + 1), ∑ b : Fin r.val → Fin d, E r b :=
    Finset.single_le_sum
      (f := fun r : Fin (s + 1) => ∑ b : Fin r.val → Fin d, E r b)
      (fun _ _ => zero_le) (Finset.mem_univ k)
  rw [hsource]
  calc
    _ = ENNReal.ofReal
          (∫ θ in (A.param i) '' (A.param i).source, f θ ∂A.riemannianVolume) :=
      (ofReal_integral_eq_lintegral_ofReal hfi.integrableOn
        (Filter.Eventually.of_forall hf₀)).symm
    _ ≤ ENNReal.ofReal (∫ θ, f θ ∂A.riemannianVolume) := ENNReal.ofReal_le_ofReal htarget
    _ = ∫⁻ θ, ENNReal.ofReal (f θ) ∂μ := hpush.symm
    _ = ∑ m : Fin A.count, ENNReal.ofReal (‖v ⟨k, (m, a)⟩‖ ^ 2) := hcomponent.symm
    _ = E k a := hselected
    _ ≤ ∑ b : Fin k.val → Fin d, E k b := hsingle
    _ ≤ ∑ r : Fin (s + 1), ∑ b : Fin r.val → Fin d, E r b := horder
    _ = ENNReal.ofReal (‖v‖ ^ 2) := hnorm.symm

end

end Schauder
