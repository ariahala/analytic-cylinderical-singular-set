import Schauder.Geometry.Sphere.LowModes.HmTranslationFirstChartJet
import Schauder.Geometry.Sphere.LowModes.HmLowJetsInTangentSobolev
import Schauder.Geometry.Sphere.Sobolev.HmWeightedJetNormParseval
import Schauder.Geometry.Link.Sobolev.LinkAllOrderWeightedJetMemLp

import Schauder.Geometry.Sphere.LowModes.HmTranslationSecondChartJet
import Schauder.Geometry.Sphere.Jets.HmProjectedFrameReconstruction

namespace Schauder

open Bundle MeasureTheory Module TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold Matrix Topology

noncomputable section

private theorem translation_unit (θ : hmSphere) : ‖θ.val‖ = 1 := by
  simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property

private theorem translation_inner_self (θ : hmSphere) : ⟪θ.val, θ.val⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, translation_unit θ, one_pow]

private theorem translation_tangent (θ : hmSphere) (c : Vec 3) :
    ⟪hmTangentProjection θ c, θ.val⟫_ℝ = 0 := by
  simp only [hmTangentProjection, inner_sub_left, real_inner_smul_left,
    translation_inner_self, mul_one, sub_self]

private theorem translation_norm_le (θ : hmSphere) (c : Vec 3) :
    ‖hmTangentProjection θ c‖ ≤ ‖c‖ := by
  let q := hmTangentProjection θ c
  let r := ⟪c, θ.val⟫_ℝ
  have hsplit : q + r • θ.val = c := sub_add_cancel _ _
  have horth : ⟪q, θ.val⟫_ℝ = 0 := translation_tangent θ c
  have hsq : ‖c‖ ^ 2 = ‖q‖ ^ 2 + r ^ 2 := by
    calc
      ‖c‖ ^ 2 = ⟪q + r • θ.val, q + r • θ.val⟫_ℝ := by
        rw [hsplit, real_inner_self_eq_norm_sq]
      _ = _ := by
        have hrev : ⟪θ.val, q⟫_ℝ = 0 := (real_inner_comm _ _).trans horth
        simp only [inner_add_left, inner_add_right, real_inner_smul_left,
          real_inner_smul_right, horth, hrev, translation_inner_self,
          mul_zero, mul_one, add_zero, zero_add]
        rw [real_inner_self_eq_norm_sq, pow_two r]
  change ‖q‖ ≤ ‖c‖
  by_contra! h
  have hs := mul_pos (sub_pos.mpr h)
    (add_pos_of_pos_of_nonneg (lt_of_le_of_lt (norm_nonneg c) h) (norm_nonneg c))
  nlinarith only [hs, hsq, sq_nonneg r]

private theorem translation_contDiffOn (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) (n : ℕ) (c : Vec 3) :
    ContDiffOn ℝ n (fun p => hmTangentProjection ((P.param i) p) c)
      (P.param i).source := by
  have hz := P.smooth_param i n
  change ContDiffOn ℝ n (fun p =>
    c - ⟪c, ((P.param i) p).val⟫_ℝ • ((P.param i) p).val) (P.param i).source
  have hc : ContDiffOn ℝ n (fun _ : Vec 2 => c) (P.param i).source :=
    contDiffOn_const
  have hinner : ContDiffOn ℝ n (fun p => ⟪c, ((P.param i) p).val⟫_ℝ)
      (P.param i).source := by
    first
    | exact ContDiffOn.inner ℝ hc hz
    | exact hc.inner hz
  exact hc.sub (hinner.smul hz)

set_option maxHeartbeats 1500000 in
/-- Contracting one chart slot recovers the projected ambient direction. -/
private theorem translation_reconstruct_slot (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) (p : Vec 2) (hp : p ∈ (P.param i).source) (a : Fin 3) :
    (∑ j : Fin 2, projectedChartCoeff (P.param i) p j a •
      linkChartVector (P.param i) j p) =
      hmTangentProjection ((P.param i) p) (EuclideanSpace.single a 1) := by
  let x := P.param i
  let θ := x p
  let z (q : Vec 2) : Vec 3 := (x q).val
  let V (j : Fin 2) := linkChartVector x j p
  let G := linkChartMetric x p
  let y : Vec 3 := EuclideanSpace.single a 1
  let Q := hmTangentProjection θ y
  let J := fderiv ℝ z p
  let K := fderiv ℝ (fun q : ℝ × Vec 2 => q.1 • z q.2) (1, p)
  have hKinj : Function.Injective K :=
    P.injective_fderiv_coneChart translation_unit hp
  have hdim : Module.finrank ℝ (ℝ × Vec 2) = Module.finrank ℝ (Vec 3) := by
    norm_num [Vec, Module.finrank_prod]
  have hKsurj : Function.Surjective K := by
    change Function.Surjective K.toLinearMap
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hKinj, hdim]
  obtain ⟨⟨r, v⟩, hv⟩ := hKsurj Q
  have hsplit : Q = r • z p + J v :=
    hv.symm.trans (P.fderiv_coneChart_apply hp r v)
  have hrad : ⟪J v, z p⟫_ℝ = 0 :=
    (real_inner_comm _ _).trans
      (P.inner_chartDerivative_radial_eq_zero translation_unit hp v)
  have hr : r = 0 := by
    have h : ⟪Q, z p⟫_ℝ = 0 := translation_tangent θ y
    rw [hsplit, inner_add_left, real_inner_smul_left,
      show ⟪z p, z p⟫_ℝ = 1 from translation_inner_self θ, mul_one, hrad, add_zero] at h
    exact h
  have hJ : J v = Q := by
    rw [hsplit, hr, zero_smul, zero_add]
  have hpair (j : Fin 2) : ⟪V j, Q⟫_ℝ = ⟪V j, y⟫_ℝ := by
    have h : ⟪V j, z p⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans
        (P.inner_chartDerivative_radial_eq_zero translation_unit hp (EuclideanSpace.single j 1))
    change ⟪V j, y - ⟪y, z p⟫_ℝ • z p⟫_ℝ = _
    rw [inner_sub_right, real_inner_smul_right, h, mul_zero, sub_zero]

  letI := P.chartedSpace
  letI := P.isManifold
  let I := 𝓘(ℝ, Vec 2)
  letI : RiemannianBundle (fun η : hmSphere => TangentSpace I η) :=
    ⟨P.inducedMetric.toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle P.inducedMetric
  let B := ((P.mdifferentiable_param i).mfderiv hp).toLinearEquiv
  let e : Basis (Fin 2) ℝ (TangentSpace I θ) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map B
  have he (j : Fin 2) : e j = P.coordinateField i j θ := by
    change mfderiv I I x p ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j) =
      P.coordinateField i j (x p)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact (P.coordinateField_param hp j).symm
  have hGram : Matrix.gram ℝ e = G := by
    ext j k
    change ⟪e j, e k⟫_ℝ = _
    rw [he j, he k]
    change ⟪P.coordinateField i j ((P.param i) p),
      P.coordinateField i k ((P.param i) p)⟫_ℝ = _
    rw [P.coordinateField_param hp j, P.coordinateField_param hp k]
    exact P.inducedMetric_chart hp j k
  let incl : hmSphere → Vec 3 := Subtype.val
  let D := mvfderiv I incl θ
  have hz : DifferentiableAt ℝ z p :=
    ((P.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt
      (by norm_num)
  have hD (j : Fin 2) : D (e j) = V j := by
    change mvfderiv I incl θ (e j) = V j
    rw [he j]
    exact P.mvfderiv_coordinateField_param hp j hz
  let w : TangentSpace I θ := B v
  let M : TangentSpace I θ →ₗ[ℝ] Vec 3 := J.toLinearMap.comp B.symm.toLinearMap
  have hM (j : Fin 2) : M (e j) = V j := by
    let t := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j
    change J (B.symm (B t)) = V j
    calc
      _ = J t := congrArg (fun b : Vec 2 => J b) (B.symm_apply_apply t)
      _ = V j := by
        dsimp only [t]
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] <;> rfl
  have hMw : M w = J v :=
    congrArg (fun b : Vec 2 => J b) (B.symm_apply_apply v)
  have hexpand : (∑ j : Fin 2, e.repr w j • V j) = Q := by
    have h := congrArg M (e.sum_repr w)
    change M (∑ j : Fin 2, e.repr w j • e j) = M w at h
    simpa only [map_sum, map_smul, hM, hMw, hJ] using h
  have hDw : D w = Q := by
    have h := congrArg (fun b : TangentSpace I θ => D b) (e.sum_repr w)
    change D (∑ j : Fin 2, e.repr w j • e j) = D w at h
    rw [map_sum] at h
    simp only [map_smul, hD] at h
    exact h.symm.trans hexpand
  have hinner (k : Fin 2) : ⟪e k, w⟫_ℝ = ⟪V k, y⟫_ℝ := by
    change ⟪D (e k), D w⟫_ℝ = _
    rw [hD, hDw, hpair]
  have hcoeff (j : Fin 2) : e.repr w j = projectedChartCoeff x p j a := by
    have h := congrFun (basis_repr_eq_inverse_gram_mulVec e w) j
    rw [hGram] at h
    change e.repr w j = ∑ k : Fin 2, G⁻¹ j k * ⟪e k, w⟫_ℝ at h
    rw [h]
    simp only [hinner]
    unfold projectedChartCoeff
    refine Finset.sum_congr rfl fun k _ => ?_
    first
    | rfl
    | simp [y, V, real_inner_comm]
    | rw [real_inner_comm (V k) y]
      simp [y, V]
    | rw [← hpair k]
      simp [Q, y, V, real_inner_comm]
  change (∑ j : Fin 2, projectedChartCoeff x p j a • V j) = Q
  simpa only [hcoeff] using hexpand

private theorem translation_continuousOn_density (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) :
    ContinuousOn (fun p => Real.sqrt (linkChartMetric (P.param i) p).det)
      (P.param i).source := by
  classical
  apply Real.continuous_sqrt.comp_continuousOn
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let x := P.param i
  let g (q : Vec 2) := linkChartMetric x q
  have hdf : ContinuousAt (fderiv ℝ (fun q : Vec 2 => (x q).val)) p :=
    ((P.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).continuousAt_fderiv
      (by norm_num)
  have hv (b : Fin 2) : ContinuousAt (linkChartVector x b) p := by
    change ContinuousAt (fun q =>
      fderiv ℝ (fun t : Vec 2 => (x t).val) q (EuclideanSpace.single b 1)) p
    exact hdf.clm_apply continuousAt_const
  have hg (b c : Fin 2) : ContinuousAt (fun q => g q b c) p :=
    (hv b).inner (hv c)
  have hprod (σ : Equiv.Perm (Fin 2)) (s : Finset (Fin 2)) :
      ContinuousAt (fun q => ∏ j ∈ s, g q (σ j) j) p := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuousAt_const
    | insert j s hj ih =>
      simp only [Finset.prod_insert hj]
      exact (hg (σ j) j).mul ih
  let term (σ : Equiv.Perm (Fin 2)) (q : Vec 2) : ℝ :=
    Equiv.Perm.sign σ • ∏ j : Fin 2, g q (σ j) j
  have hterm (σ : Equiv.Perm (Fin 2)) : ContinuousAt (term σ) p := by
    have hsign : ContinuousAt (fun _ : Vec 2 => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
      continuousAt_const
    apply (hsign.mul (hprod σ Finset.univ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q => by
      simp only [term, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
  have hsum (s : Finset (Equiv.Perm (Fin 2))) :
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

private theorem translation_integrable_density (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) :
    Integrable (fun p => Real.sqrt (linkChartMetric (P.param i) p).det)
      ((volume : Measure (Vec 2)).restrict (P.integrationCell i)) := by
  let μ : Measure (Vec 2) := volume
  let x := P.param i
  let S := P.integrationCell i
  let D (p : Vec 2) := Real.sqrt (linkChartMetric x p).det
  have hS : MeasurableSet S := P.measurableSet_integrationCell i
  have hsub : S ⊆ x.source := fun _ hp => hp.1
  have hD : ContinuousOn D x.source := translation_continuousOn_density P i
  letI := P.chartedSpace
  letI := P.isManifold
  letI : CompactSpace hmSphere := isCompact_iff_compactSpace.mp P.compact_link
  letI : IsFiniteMeasure P.riemannianVolume := by
    letI : RiemannianBundle (fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ) :=
      ⟨P.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle P.inducedMetric
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Vec 2)) (n := ∞) (F := Vec 2)
      (V := fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ)
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere)
    infer_instance

  -- Exhaust the cell by finite-measure sets with bounded density before
  -- applying change of variables; integrability on the whole cell is the goal.
  let ν := μ.withDensity (fun p => ENNReal.ofReal (D p))
  let T (n : ℕ) :=
    (S ∩ {p | D p ≤ (n : ℝ)}) ∩ Metric.closedBall (0 : Vec 2) (n : ℝ)
  have hTsub (n : ℕ) : T n ⊆ S := fun _ hp => hp.1.1
  have hDsub : Continuous (fun p : S => D p.val) :=
    continuousOn_iff_continuous_restrict.mp (hD.mono hsub)
  have hTm (n : ℕ) : MeasurableSet (T n) := by
    have hpre : MeasurableSet {p : S | D p.val ≤ (n : ℝ)} :=
      hDsub.measurable measurableSet_Iic
    have himage :
        (Subtype.val : S → Vec 2) '' {p : S | D p.val ≤ (n : ℝ)} =
          S ∩ {p | D p ≤ (n : ℝ)} := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, hq⟩
      · rintro ⟨hp, hpn⟩
        exact ⟨⟨p, hp⟩, hpn, rfl⟩
    have hemb := MeasurableEmbedding.subtype_coe hS
    have hm : MeasurableSet
        ((Subtype.val : S → Vec 2) '' {p : S | D p.val ≤ (n : ℝ)}) := by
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
  have hν (n : ℕ) : ν (T n) = P.riemannianVolume (x '' T n) := by
    have hfinite : μ (T n) < ⊤ :=
      (measure_mono (show T n ⊆ Metric.closedBall (0 : Vec 2) (n : ℝ) from
        fun _ hp => hp.2)).trans_lt (isCompact_closedBall (0 : Vec 2) (n : ℝ)).measure_lt_top
    letI : IsFiniteMeasure (μ.restrict (T n)) :=
      ⟨by simpa only [Measure.restrict_apply_univ] using hfinite⟩
    have hDi : Integrable D (μ.restrict (T n)) := by
      refine (integrable_const (n : ℝ)).mono' ?_ ?_
      · exact (hD.mono ((hTsub n).trans hsub)).aestronglyMeasurable (hTm n)
      · filter_upwards [ae_restrict_mem (hTm n)] with p hp
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact hp.1.2
    have hvolume : ∫ p in T n, D p ∂μ = (P.riemannianVolume (x '' T n)).toReal := by
      symm
      simpa [x, D, μ, measureReal_def] using
        (P.setIntegral_riemannianVolume_param_image (i := i) (hTm n)
          ((hTsub n).trans hsub) (fun _ => (1 : ℝ)))
    have hnonneg : 0 ≤ᵐ[μ.restrict (T n)] D :=
      Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _
    calc
      ν (T n) = ∫⁻ p in T n, ENNReal.ofReal (D p) ∂μ := withDensity_apply _ (hTm n)
      _ = ENNReal.ofReal (∫ p in T n, D p ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hDi hnonneg).symm
      _ = P.riemannianVolume (x '' T n) := by
        rw [hvolume, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hνUnion : ν (⋃ n, T n) = ⨆ n, ν (T n) := by
    first
    | exact hmono.measure_iUnion
    | exact measure_iUnion_eq_iSup hmono.directed_le
    | exact measure_iUnion_eq_iSup hmono
  have hmass : ν S ≤ P.riemannianVolume Set.univ := by
    rw [← hUnion, hνUnion]
    exact iSup_le fun n => (hν n).le.trans (measure_mono (Set.subset_univ _))
  change Integrable D (μ.restrict S)
  refine ⟨(hD.mono hsub).aestronglyMeasurable hS, ?_⟩
  have hlt : (∫⁻ p in S, ENNReal.ofReal (D p) ∂μ) < ⊤ := by
    rw [← withDensity_apply _ hS]
    exact hmass.trans_lt (lt_top_iff_ne_top.mpr (measure_ne_top _ _))
  have hnorm (p : Vec 2) : ‖D p‖ = D p :=
    (Real.norm_eq_abs (D p)).trans (abs_of_nonneg (Real.sqrt_nonneg _))
  rw [hasFiniteIntegral_iff_norm]
  simpa only [hnorm] using hlt

/-- The square of the frame weight is the chart volume density. -/
private theorem translation_memLp_weighted_frame (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) (F : Vec 2 → Vec 3) (M : ℝ)
    (hF : ContinuousOn F (P.param i).source)
    (hM : ∀ p ∈ P.integrationCell i, ‖F p‖ ≤ M) :
    MemLp ((P.integrationCell i).indicator (fun p =>
      Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • F p))
      2 (volume : Measure (Vec 2)) := by
  let μ : Measure (Vec 2) := volume
  let S := P.integrationCell i
  let D (p : Vec 2) := Real.sqrt (linkChartMetric (P.param i) p).det
  let G (p : Vec 2) := Real.sqrt (D p) • F p
  have hS : MeasurableSet S := P.measurableSet_integrationCell i
  have hsub : S ⊆ (P.param i).source := fun _ hp => hp.1
  have hD : ContinuousOn D (P.param i).source := translation_continuousOn_density P i
  have hG : ContinuousOn G (P.param i).source :=
    (Real.continuous_sqrt.comp_continuousOn hD).smul hF
  have hGm : AEStronglyMeasurable G (μ.restrict S) :=
    (hG.mono hsub).aestronglyMeasurable hS
  have hm : AEStronglyMeasurable (S.indicator G) μ := by
    first
    | exact (aestronglyMeasurable_indicator_iff hS).2 hGm
    | exact hGm.indicator hS
  change MemLp (S.indicator G) 2 μ
  refine (memLp_two_iff_integrable_sq_norm hm).2 ?_
  have hs : (fun p => ‖S.indicator G p‖ ^ 2) =
      S.indicator (fun p => D p * ‖F p‖ ^ 2) := by
    funext p
    by_cases hp : p ∈ S
    · simp only [Set.indicator_of_mem hp]
      change ‖Real.sqrt (D p) • F p‖ ^ 2 = D p * ‖F p‖ ^ 2
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (Real.sqrt_nonneg _)]
    · simp only [Set.indicator_of_notMem hp, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rw [hs, integrable_indicator_iff hS]
  have hDi : Integrable D (μ.restrict S) := translation_integrable_density P i
  refine (hDi.const_mul (M ^ 2)).mono' ?_ ?_
  · exact ((hD.mul (hF.norm.pow 2)).mono hsub).aestronglyMeasurable hS
  · filter_upwards [ae_restrict_mem hS] with p hp
    have hDp : 0 ≤ D p := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hDp (sq_nonneg _))]
    have hsq : ‖F p‖ ^ 2 ≤ M ^ 2 := by
      gcongr
      exact hM p hp
    exact (mul_le_mul_of_nonneg_left hsq hDp).trans_eq (mul_comm _ _)

private theorem translation_projected_single_norm_le (θ : hmSphere) (b : Fin 3) :
    ‖hmTangentProjection θ (EuclideanSpace.single b 1)‖ ≤ 1 := by
  calc
    _ ≤ ‖(EuclideanSpace.single b 1 : Vec 3)‖ := translation_norm_le _ _
    _ = 1 := by simp

private theorem translation_neg_inner_smul_norm_le (c y w : Vec 3)
    (hy : ‖y‖ ≤ 1) (hw : ‖w‖ ≤ 1) :
    ‖(-⟪c, y⟫_ℝ) • w‖ ≤ ‖c‖ := by
  rw [norm_smul, norm_neg, Real.norm_eq_abs]
  calc
    |⟪c, y⟫_ℝ| * ‖w‖ ≤ (‖c‖ * ‖y‖) * ‖w‖ :=
      mul_le_mul_of_nonneg_right (abs_real_inner_le_norm c y) (norm_nonneg w)
    _ ≤ (‖c‖ * 1) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hy (norm_nonneg c)) hw
        (norm_nonneg w) (mul_nonneg (norm_nonneg c) zero_le_one)
    _ = ‖c‖ := by simp only [mul_one]

private theorem translation_continuousOn_neg_inner_smul (c : Vec 3)
    {S : Set (Vec 2)} {Y W : Vec 2 → Vec 3}
    (hY : ContinuousOn Y S) (hW : ContinuousOn W S) :
    ContinuousOn (fun p => (-⟪c, Y p⟫_ℝ) • W p) S := by
  let L : Vec 3 →L[ℝ] ℝ := innerSL ℝ c
  have hinner : ContinuousOn (fun p => ⟪c, Y p⟫_ℝ) S :=
    L.continuous.comp_continuousOn hY
  exact hinner.neg.smul hW
private theorem translation_memLp_of_frame (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (i : Fin P.count) (k : Fin 3) (b : Fin k.val → Fin 3)
    (F : Vec 2 → Vec 3) (hF : ContinuousOn F (P.param i).source)
    (hB : ∀ p ∈ P.integrationCell i, ‖F p‖ ≤ ‖c‖)
    (hEq : ∀ p ∈ P.integrationCell i,
      (∑ I : Fin k.val → Fin 2,
        (∏ r : Fin k.val, projectedChartCoeff (P.param i) p (I r) (b r)) •
          hmChartJet (P.param i) (fun θ => hmTangentProjection θ c) k.val p I) = F p) :
    MemLp (hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c) ⟨k, (i, b)⟩)
      2 (volume : Measure (Vec 2)) := by
  have hfun : hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c) ⟨k, (i, b)⟩ =
      (P.integrationCell i).indicator (fun p =>
        Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • F p) := by
    funext p
    unfold hmWeightedJet
    by_cases hp : p ∈ P.integrationCell i
    · simp only [Set.indicator_of_mem hp]
      exact congrArg (fun v : Vec 3 =>
        Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • v) (hEq p hp)
    · simp only [Set.indicator_of_notMem hp]
  rw [hfun]
  exact translation_memLp_weighted_frame P i F ‖c‖ hF hB

private theorem translation_memLp_value (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (i : Fin P.count) (a : Fin 0 → Fin 3) :
    MemLp (hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c)
      ⟨⟨0, by decide⟩, (i, a)⟩) 2 (volume : Measure (Vec 2)) := by
  refine translation_memLp_of_frame P c i ⟨0, by decide⟩ a
    (fun p => hmTangentProjection ((P.param i) p) c)
    (translation_contDiffOn P i 1 c).continuousOn
    (fun p _ => translation_norm_le ((P.param i) p) c) ?_
  intro p _
  have hsum (f : (Fin 0 → Fin 2) → Vec 3) : (∑ I, f I) = f Fin.elim0 := by
    apply Finset.sum_eq_single Fin.elim0
    · intro I _ hI
      exact (hI (funext fun r => Fin.elim0 r)).elim
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [hsum]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul, hmChartJet]

set_option maxHeartbeats 1500000 in
private theorem translation_memLp_first (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (i : Fin P.count) (a : Fin 1 → Fin 3) :
    MemLp (hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c)
      ⟨⟨1, by decide⟩, (i, a)⟩) 2 (volume : Measure (Vec 2)) := by
  let x := P.param i
  let z (p : Vec 2) := (x p).val
  let W (b : Fin 3) (p : Vec 2) := hmTangentProjection (x p) (EuclideanSpace.single b 1)
  have hz : ContinuousOn z x.source := (P.smooth_param i 1).continuousOn
  have hW : ContinuousOn (W (a 0)) x.source :=
    (translation_contDiffOn P i 1 (EuclideanSpace.single (a 0) 1)).continuousOn
  refine translation_memLp_of_frame P c i ⟨1, by decide⟩ a
    (fun p => (-⟪c, z p⟫_ℝ) • W (a 0) p)
    (translation_continuousOn_neg_inner_smul c hz hW)
    (fun p _ => translation_neg_inner_smul_norm_le c (z p) (W (a 0) p)
      (translation_unit (x p)).le (translation_projected_single_norm_le (x p) (a 0))) ?_
  · intro p hp
    let slots : (Fin 1 → Fin 2) ≃ Fin 2 :=
      { toFun := fun I => I 0
        invFun := fun b _ => b
        left_inv := by
          intro I
          funext r
          fin_cases r <;> rfl
        right_inv := fun _ => rfl }
    calc
      _ = ∑ b : Fin 2, (-⟪c, z p⟫_ℝ) •
          (projectedChartCoeff x p b (a 0) • linkChartVector x b p) := by
        refine Fintype.sum_equiv slots _ _ ?_
        intro I
        rw [Fin.prod_univ_one, hmChartJet_one_translation P i p hp.1 c I]
        exact smul_comm _ _ _
      _ = _ := by
        rw [← Finset.smul_sum, translation_reconstruct_slot P i p hp.1 (a 0)]
set_option maxHeartbeats 1500000 in
private theorem translation_memLp_second (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (i : Fin P.count) (a : Fin 2 → Fin 3) :
    MemLp (hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c)
      ⟨⟨2, by decide⟩, (i, a)⟩) 2 (volume : Measure (Vec 2)) := by
  let x := P.param i
  let W (b : Fin 3) (p : Vec 2) := hmTangentProjection (x p) (EuclideanSpace.single b 1)
  have hW (b : Fin 3) : ContinuousOn (W b) x.source :=
    (translation_contDiffOn P i 1 (EuclideanSpace.single b 1)).continuousOn
  refine translation_memLp_of_frame P c i ⟨2, by decide⟩ a
    (fun p => (-⟪c, W (a 0) p⟫_ℝ) • W (a 1) p)
    (translation_continuousOn_neg_inner_smul c (hW (a 0)) (hW (a 1)))
    (fun p _ => translation_neg_inner_smul_norm_le c (W (a 0) p) (W (a 1) p)
      (translation_projected_single_norm_le (x p) (a 0))
      (translation_projected_single_norm_le (x p) (a 1))) ?_
  · intro p hp
    let V (b : Fin 2) := linkChartVector x b p
    let C (b : Fin 2) (d : Fin 3) := projectedChartCoeff x p b d
    let slots : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun I => (I 0, I 1)
        invFun := fun q => Fin.cases q.1 (fun _ => q.2)
        left_inv := by
          intro I
          funext r
          fin_cases r <;> rfl
        right_inv := by
          rintro ⟨b, d⟩
          rfl }
    have hrec (d : Fin 3) : (∑ b : Fin 2, C b d • V b) = W d p :=
      translation_reconstruct_slot P i p hp.1 d
    calc
      _ = ∑ q : Fin 2 × Fin 2,
          (-(C q.1 (a 0) * ⟪c, V q.1⟫_ℝ)) • (C q.2 (a 1) • V q.2) := by
        refine Fintype.sum_equiv slots _ _ ?_
        intro I
        rw [Fin.prod_univ_two,
          hmChartJet_two_translation P i c (⟨p, hp.1⟩ : (P.param i).source) I]
        change (C (I 0) (a 0) * C (I 1) (a 1)) •
            ((-⟪c, V (I 0)⟫_ℝ) • V (I 1)) =
          (-(C (I 0) (a 0) * ⟪c, V (I 0)⟫_ℝ)) • (C (I 1) (a 1) • V (I 1))
        simp only [smul_smul]
        congr 1
        ring
      _ = (-(∑ b : Fin 2, C b (a 0) * ⟪c, V b⟫_ℝ)) • W (a 1) p := by
        rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib, Finset.sum_smul]
        refine Finset.sum_congr rfl fun b _ => ?_
        change (∑ d : Fin 2, (-(C b (a 0) * ⟪c, V b⟫_ℝ)) • (C d (a 1) • V d)) =
          (-(C b (a 0) * ⟪c, V b⟫_ℝ)) • W (a 1) p
        rw [← Finset.smul_sum, hrec (a 1)]
      _ = _ := by
        have hinner : (∑ b : Fin 2, C b (a 0) * ⟪c, V b⟫_ℝ) =
            ⟪c, W (a 0) p⟫_ℝ := by
          rw [← hrec (a 0), inner_sum]
          simp only [real_inner_smul_right]
        rw [hinner]

private theorem translation_memLp_weightedJet_two (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (t : LinkJetIndex P 2) :
    MemLp (hmWeightedJet P (fun θ => hmTangentProjection θ c) t)
      2 (volume : Measure (Vec 2)) := by
  obtain ⟨⟨j, hj⟩, i, a⟩ := t
  have hjcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hjcases with h | h | h
  · subst j
    exact translation_memLp_value P c i a
  · subst j
    exact translation_memLp_first P c i a
  · subst j
    exact translation_memLp_second P c i a

theorem LinkAtlas.exists_hmTranslation_tangentSobolev_two
    (P : LinkAtlas 2 hmSphere) (c : Vec 3) :
    ∃ v : LinkJetL2 P 2, v ∈ hmTangentSobolevSubspace P 2 ∧
      ∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet P (fun θ => hmTangentProjection θ c) t p := by
  let u (θ : hmSphere) := hmTangentProjection θ c
  have hmem (t : LinkJetIndex P 2) :
      MemLp (hmWeightedJet P u t) 2 (volume : Measure (Vec 2)) :=
    translation_memLp_weightedJet_two P c t
  let v : LinkJetL2 P 2 :=
    WithLp.toLp 2 (fun t : LinkJetIndex P 2 => (hmem t).toLp (hmWeightedJet P u t))
  have hv (t : LinkJetIndex P 2) : ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet P u t p := by
    change ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ((hmem t).toLp (hmWeightedJet P u t)) p = hmWeightedJet P u t p
    exact (hmem t).coeFn_toLp
  refine ⟨v, ?_, hv⟩
  unfold hmTangentSobolevSubspace
  apply Submodule.le_topologicalClosure
  apply Submodule.subset_span
  exact ⟨u, fun θ => translation_tangent θ c,
    fun i n => translation_contDiffOn P i n c, hv⟩

end

end Schauder
