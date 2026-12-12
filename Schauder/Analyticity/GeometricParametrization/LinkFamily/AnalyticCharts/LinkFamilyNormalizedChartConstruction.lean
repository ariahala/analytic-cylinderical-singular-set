import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyChartC2Convergence
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMinimalGraphAtlas
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderConeIntegral
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderTangentTrace
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelLinkFrameStationarity

/-! # The normalized chart of a local family of spherical minimal links -/

namespace Schauder.Analyticity

open Bundle Filter MeasureTheory Metric Set TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

open private coneFirstVariationDensity continuous_coneFirstVariationDensity
  hasCompactSupport_coneFirstVariationDensity linkConeFirstVariation_eq_integral
  from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderConeIntegral
open private LinkAtlas.isFiniteMeasure_riemannianVolume
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
open private framePair framePair_chart framePair_trace
  from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelLinkFrameStationarity
open private trace_gramInv_pairing from Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartJacobianVariation

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private def angularTrace (X : Vec d → Vec d) (r : ℝ) (θ : Γ) : ℝ :=
  ∑ a : Fin d, ⟪fderiv ℝ X (r • θ.val) (projectedTangentCoord θ a).val,
    (projectedTangentCoord θ a).val⟫_ℝ

private theorem angularTrace_eq_trace_projection (θ : Γ) (D : Vec d →L[ℝ] Vec d) :
    (∑ a : Fin d, ⟪D (projectedTangentCoord θ a).val,
      (projectedTangentCoord θ a).val⟫_ℝ) =
    LinearMap.trace ℝ (Vec d) (D.comp (linkTangentFiber Γ θ).starProjection).toLinearMap := by
  let P := (linkTangentFiber Γ θ).starProjection
  have hComp : (D.comp (linkConeTangentProjection θ)).toLinearMap =
      (InnerProductSpace.rankOne ℝ (D θ.val) θ.val).toLinearMap + (D.comp P).toLinearMap := by
    change (D.comp (InnerProductSpace.rankOne ℝ θ.val θ.val + P)).toLinearMap = _
    rw [ContinuousLinearMap.comp_add, InnerProductSpace.comp_rankOne]
    rfl
  have h := trace_comp_linkConeTangentProjection θ D
  rw [hComp, map_add, InnerProductSpace.trace_rankOne, real_inner_comm θ.val (D θ.val)] at h
  exact add_left_cancel h.symm

private theorem framePair_radial_test (X : Vec d → Vec d) (hX : ContDiff ℝ 1 X)
    (r : ℝ) (θ : Γ) :
    framePair A (fun x : Γ => X (r • x.val)) Subtype.val θ = r * angularTrace X r θ := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let Y : Γ → Vec d := fun x => X (r • x.val)
  have hz : ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 1 (Subtype.val : Γ → Vec d) :=
    A.contMDiff_subtype_val.of_le (by simp)
  have hscale : ContDiff ℝ 1 (fun z : Vec d => r • z) := contDiff_id.const_smul r
  have hy : ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 1 Y :=
    hX.contMDiff.comp (hscale.contMDiff.comp hz)
  have hsym : framePair A Y Subtype.val θ = framePair A Subtype.val Y θ := by
    unfold framePair
    exact Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  rw [hsym]
  obtain ⟨i, hi⟩ := A.covers θ
  let p := (A.param i).symm θ
  have hp := (A.param i).map_target hi
  have he : A.param i p = θ := (A.param i).right_inv hi
  rw [← he, framePair_chart A Subtype.val Y hz hy hp]
  let L := fderiv ℝ (fun q => (A.param i q).val) p
  let D := fderiv ℝ X (r • (A.param i p).val)
  have hchart : HasFDerivAt (fun q => (A.param i q).val) L p :=
    ((A.smooth_param i 1).differentiableOn one_ne_zero p hp).differentiableAt
      ((A.param i).open_source.mem_nhds hp) |>.hasFDerivAt
  have hpart (a : Fin l) : chartPartial a (Y ∘ A.param i) p =
      r • D (L (EuclideanSpace.single a 1)) := by
    have h := ((hX.differentiable one_ne_zero (r • (A.param i p).val)).hasFDerivAt.comp p
      (hchart.const_smul r)).fderiv
    change fderiv ℝ (fun q => X (r • (A.param i q).val)) p = D.comp (r • L) at h
    change fderiv ℝ (fun q => X (r • (A.param i q).val)) p (EuclideanSpace.single a 1) = _
    rw [h]
    simp [ContinuousLinearMap.comp_apply]
  have hgram : linkChartMetric (A.param i) p =
      Matrix.gram ℝ (fun j : Fin l => L (EuclideanSpace.single j 1)) := by
    ext a b
    rfl
  let H : Matrix (Fin l) (Fin l) ℝ :=
    fun a b => ⟪L (EuclideanSpace.single a 1), D (L (EuclideanSpace.single b 1))⟫_ℝ
  have htrace := trace_gramInv_pairing L (A.regular_param i p hp) D
  change ((Matrix.gram ℝ (fun j : Fin l => L (EuclideanSpace.single j 1)))⁻¹ * H).trace =
    LinearMap.trace ℝ (Vec d) (D.comp L.range.starProjection).toLinearMap at htrace
  rw [← hgram] at htrace
  rw [angularTrace, angularTrace_eq_trace_projection, A.linkTangentFiber_eq_range_chartDerivative hp,
    ← htrace]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [hpart, real_inner_smul_right]
  change _ * (r * ⟪L (EuclideanSpace.single b 1), D (L (EuclideanSpace.single a 1))⟫_ℝ) =
    r * (_ * ⟪L (EuclideanSpace.single b 1), D (L (EuclideanSpace.single a 1))⟫_ℝ)
  ring

private theorem angularTrace_radial_balance (hmin : is_minimal_spherical_link A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (X : Vec d → Vec d) (hX : ContDiff ℝ 1 X)
    (r : ℝ) :
    r * (∫ θ, angularTrace X r θ ∂A.riemannianVolume) =
      (l : ℝ) * ∫ θ, ⟪X (r • θ.val), θ.val⟫_ℝ ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let Y : Γ → Vec d := fun x => X (r • x.val)
  have hz : ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 1 (Subtype.val : Γ → Vec d) :=
    A.contMDiff_subtype_val.of_le (by simp)
  have hscale : ContDiff ℝ 1 (fun z : Vec d => r • z) := contDiff_id.const_smul r
  have hY : ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 1 Y :=
    hX.contMDiff.comp (hscale.contMDiff.comp hz)
  obtain ⟨f, hf, heq⟩ := exists_continuous_modelLinkFrameAccelerationTrace A Y hY
  have hf' (θ : Γ) : f θ = r * angularTrace X r θ := by
    obtain ⟨i, hi⟩ := A.covers θ
    let p := (A.param i).symm θ
    have hp := (A.param i).map_target hi
    have hθ : A.param i p = θ := (A.param i).right_inv hi
    calc
      f θ = modelLinkFrameAccelerationTrace A Y i p := by simpa only [hθ] using (heq i p hp).symm
      _ = framePair A Y Subtype.val (A.param i p) := framePair_trace A Y hY hp
      _ = _ := by simpa only [hθ] using framePair_radial_test (A := A) X hX r (A.param i p)
  calc
    _ = ∫ θ, f θ ∂A.riemannianVolume := by simp_rw [hf', integral_const_mul]
    _ = ∑ i : Fin A.count, ∫ p in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) p).det * modelLinkFrameAccelerationTrace A Y i p := by
      rw [integral_link_eq_sum_chartCells A
        (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
      apply Finset.sum_congr rfl
      intro i _
      refine setIntegral_congr_fun (A.measurableSet_integrationCell i) fun p hp => ?_
      rw [heq i p hp.1]
    _ = _ := by
      rw [modelLink_integral_frame_acceleration A hmin hs Y hY]
      simp only [Y, real_inner_comm]

set_option maxHeartbeats 850000 in
/-- A compact minimal spherical link of positive dimension has a stationary radial cone. -/
theorem is_stationary_link_cone_of_minimal_spherical_link (A : LinkAtlas l Γ)
    (hl : 0 < l) (hmin : is_minimal_spherical_link A) :
    is_stationary_link_cone A := by
  intro X hX hc
  have hs (θ : Γ) : ‖θ.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hmin.2.1 θ.property)
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let G (r : ℝ) (θ : Γ) : ℝ := ⟪X (r • θ.val), θ.val⟫_ℝ
  let R (r : ℝ) (θ : Γ) : ℝ := ⟪fderiv ℝ X (r • θ.val) θ.val, θ.val⟫_ℝ
  let F (z : ℝ × Γ) : ℝ := z.1 ^ l * R z.1 z.2 + (z.1 ^ (l - 1) * (l : ℝ)) * G z.1 z.2
  have hf : Continuous F := by
    have hθ : Continuous (fun z : ℝ × Γ => z.2.val) := continuous_subtype_val.comp continuous_snd
    have hp : Continuous (fun z : ℝ × Γ => z.1 • z.2.val) := continuous_fst.smul hθ
    exact ((continuous_fst.pow l).mul (((hX.continuous_fderiv one_ne_zero).comp hp).clm_apply hθ |>.inner hθ)).add
      (((continuous_fst.pow (l - 1)).mul continuous_const).mul ((hX.continuous.comp hp).inner hθ))
  have hsupport : HasCompactSupport F := by
    obtain ⟨b, hb⟩ := hc.isBounded.subset_closedBall (0 : Vec d)
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc (a := -b) (b := b)).prod (isCompact_univ (X := Γ)))
    intro z hz
    have hm : z.1 • z.2.val ∈ tsupport X := by
      by_contra hn
      exact hz (by simp [F, G, R, image_eq_zero_of_notMem_tsupport hn,
        fderiv_of_notMem_tsupport (𝕜 := ℝ) hn])
    have hn := mem_closedBall_zero_iff.mp (hb hm)
    rw [norm_smul, hs z.2, mul_one, Real.norm_eq_abs, abs_le] at hn
    exact ⟨hn, mem_univ _⟩
  let μ : Measure (ℝ × Γ) := (volume.restrict (Ioi (0 : ℝ))).prod A.riemannianVolume
  have hsum : Integrable (coneFirstVariationDensity (Γ := Γ) l X) μ :=
    ((continuous_coneFirstVariationDensity A hX).integrable_of_hasCompactSupport
      (hasCompactSupport_coneFirstVariationDensity A hs hc)).mono_measure
        (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hF : Integrable F μ := (hf.integrable_of_hasCompactSupport hsupport).mono_measure
    (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hFzero (θ : Γ) : ∫ r in Ioi (0 : ℝ), F (r, θ) = 0 := by
    let H (r : ℝ) := r ^ l * G r θ
    have hderiv (r : ℝ) : HasDerivAt (fun s => G s θ) (R r θ) r := by
      have h : HasDerivAt (fun s : ℝ => X (s • θ.val))
          (fderiv ℝ X (r • θ.val) θ.val) r := by
        simpa only [Function.comp_def, id_eq, one_smul] using
          (hX.differentiable one_ne_zero (r • θ.val)).hasFDerivAt.comp_hasDerivAt r
            ((hasDerivAt_id r).smul_const θ.val)
      let L : Vec d →L[ℝ] ℝ := ∑ a : Fin d, θ.val a • EuclideanSpace.proj (𝕜 := ℝ) a
      have hL (u : Vec d) : L u = ⟪u, θ.val⟫_ℝ := by
        simp [L, PiLp.inner_apply]
      have h' : HasDerivAt (fun s => L (X (s • θ.val)))
          (L (fderiv ℝ X (r • θ.val) θ.val)) r := L.hasFDerivAt.comp_hasDerivAt r h
      simpa only [G, R, hL] using h'
    have hdH (r : ℝ) : deriv H r = F (r, θ) := by
      have h := ((hasDerivAt_pow l r).mul (hderiv r)).deriv
      change deriv (fun s => s ^ l * G s θ) r = _ at h
      rw [show deriv H r = _ from h]
      dsimp [F]
      ring
    have hG : ContDiff ℝ 1 (fun r => G r θ) :=
      (hX.comp (contDiff_id.smul contDiff_const)).inner ℝ contDiff_const
    have hH : ContDiff ℝ 1 H := (contDiff_id.pow l).mul hG
    have hcH : HasCompactSupport H := by
      obtain ⟨b, hb⟩ := hc.isBounded.subset_closedBall (0 : Vec d)
      apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -b) (b := b))
      intro r hr
      have hm : r • θ.val ∈ tsupport X := by
        by_contra hn
        exact hr (by simp [H, G, image_eq_zero_of_notMem_tsupport hn])
      have hn := mem_closedBall_zero_iff.mp (hb hm)
      rwa [norm_smul, hs θ, mul_one, Real.norm_eq_abs, abs_le] at hn
    simp_rw [← hdH]
    rw [hcH.integral_Ioi_deriv_eq hH 0]
    simp [H, zero_pow hl.ne']
  have hLink (r : ℝ) (_hr : 0 < r) :
      ∫ θ, coneFirstVariationDensity (Γ := Γ) l X (r, θ) ∂A.riemannianVolume =
      ∫ θ, F (r, θ) ∂A.riemannianVolume := by
    have hθ : Continuous (Subtype.val : Γ → Vec d) := continuous_subtype_val
    have hscale : Continuous (fun θ : Γ => r • θ.val) :=
      (show Continuous (fun _ : Γ => r) from continuous_const).smul hθ
    have hD : Continuous (fun θ : Γ => fderiv ℝ X (r • θ.val)) :=
      (hX.continuous_fderiv one_ne_zero).comp hscale
    have hRc : Continuous (R r) := (hD.clm_apply hθ).inner hθ
    have hGc : Continuous (G r) := (hX.continuous.comp hscale).inner hθ
    have hR := hRc.integrable_of_hasCompactSupport (μ := A.riemannianVolume)
      (HasCompactSupport.of_compactSpace _)
    have hG := hGc.integrable_of_hasCompactSupport (μ := A.riemannianVolume)
      (HasCompactSupport.of_compactSpace _)
    have hA : Integrable (angularTrace X r) A.riemannianVolume := by
      apply Continuous.integrable_of_hasCompactSupport
      · apply continuous_finsetSum
        intro a _
        have he : Continuous (fun θ : Γ => (projectedTangentCoord θ a).val) := by
          change Continuous (fun θ : Γ => (linkTangentFiber Γ θ).starProjection (EuclideanSpace.single a 1))
          exact (continuous_linkTangentProjection A).clm_apply continuous_const
        exact (hD.clm_apply he).inner he
      · exact HasCompactSupport.of_compactSpace _
    change (∫ θ, r ^ l * (R r θ + angularTrace X r θ) ∂A.riemannianVolume) = _
    simp only [F, integral_const_mul, integral_add hR hA,
      integral_add (hR.const_mul _) (hG.const_mul _)]
    have hb := angularTrace_radial_balance hmin hs X hX r
    have hpow : r ^ l = r ^ (l - 1) * r := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l)]
    have ha : r ^ l * (∫ θ, angularTrace X r θ ∂A.riemannianVolume) =
        r ^ (l - 1) * (l : ℝ) * ∫ θ, G r θ ∂A.riemannianVolume := by
      rw [hpow, mul_assoc, hb, mul_assoc]
    rw [mul_add, ha]
  rw [linkConeFirstVariation_eq_integral A hs hX hc,
    ← integral_integral_swap (f := fun r θ => coneFirstVariationDensity (Γ := Γ) l X (r, θ)) hsum]
  have hEq : ∫ r in Ioi (0 : ℝ), (∫ θ, coneFirstVariationDensity (Γ := Γ) l X (r, θ) ∂A.riemannianVolume) =
      ∫ r in Ioi (0 : ℝ), (∫ θ, F (r, θ) ∂A.riemannianVolume) :=
    setIntegral_congr_fun measurableSet_Ioi hLink
  rw [hEq, integral_integral_swap (f := fun r θ => F (r, θ)) hF]
  simp only [hFzero, integral_zero]

/-- An open family of spherical minimal graphs with isolated radial vertices
defines the normalized chart, with its compact-open C² limit. -/
theorem exists_normalizedLinkChart_of_local_family
    (U : Set ↥(linkDegreeOneSubspace A k))
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv₀ : v 0 = 0) (hl : 0 < l)
    (hFamily : ∀ b ∈ U, isC2MinimalLinkGraph A (v b) ∧
      (∃ w : SmoothNormalSection A, w.val = v b ∧ normalizedLinkParameter A k w b) ∧
      ∃ B : LinkAtlas l (range (linkDirection (v b))), is_minimal_spherical_link B)
    (hVertex : ∀ b ∈ U, has_isolated_cone_vertex l (range (linkDirection (v b))))
    (hJoint : ∀ i : Fin A.count, ContDiffOn ℝ ∞
      (fun z : ↥(linkDegreeOneSubspace A k) × Vec l => (v z.1 (A.param i z.2)).val)
      (U ×ˢ (A.param i).source)) :
    ∃ chart : NormalizedLinkChart A k, chart.domain = U ∧
      ∀ b : chart.domain, (chart.height b).val = v b.val := by
  have hh (b : U) := (hFamily b.val b.property).2.1
  choose w hw hnorm using hh
  have hmin (b : U) : isMinimalLinkGraph A (w b) := by
    have hm := hFamily b.val b.property
    rw [← hw b] at hm
    obtain ⟨B,hB⟩ := hm.2.2
    refine ⟨hm.1.1, fun i p hp => ((hm.1.2.2 i).2 p hp).1,
      B, hB, is_stationary_link_cone_of_minimal_spherical_link B hl hB, ?_⟩
    simpa only [hw b] using hVertex b.val b.property
  have htend := tendsToZeroC2_of_joint_height U v hU h₀ hv₀ w hw hJoint
  let chart : NormalizedLinkChart A k :=
    { domain := U
      isOpen_domain := hU
      zero_mem := h₀
      height := w
      height_zero := (hw ⟨0,h₀⟩).trans hv₀
      parameter := hnorm
      minimal := hmin
      height_tendsto := htend }
  exact ⟨chart, rfl, hw⟩

end
end Schauder.Analyticity
