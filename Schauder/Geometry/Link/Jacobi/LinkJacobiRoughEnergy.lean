import Schauder.Geometry.Link.Jacobi.LinkIntegratedRoughEnergy
import Schauder.Geometry.Link.Jacobi.LinkJacobi
import Schauder.Geometry.Link.Charts.LinkProjectedChartVector
import Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameContinuous

/-! The Jacobi energy identity on the smooth core of the angular Sobolev space. -/

namespace Schauder

open Bundle Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The actual Jacobi pairing is the rough Laplacian pairing plus the
sum of squared second fundamental form pairings. -/
theorem linkJacobiAt_self_pairing (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let v := (u.val ((A.param i) p.val)).val
    ⟪v, linkJacobiAt A u i p⟫_ℝ =
      (∑ a : Fin d, ⟪v, linkFrameJet (A.param i) u.val 2 (fun _ => a) p.val⟫_ℝ) +
      ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i p a b, v⟫_ℝ ^ 2 := by
  intro v
  change ⟪v, linkNormalLaplacianAt A u i p +
    ∑ a : Fin d, ∑ b : Fin d,
      ⟪linkSecondFormFrame A i p a b, v⟫_ℝ • linkSecondFormFrame A i p a b⟫_ℝ = _
  rw [inner_add_right]
  simp only [linkNormalLaplacianAt, inner_sum, real_inner_smul_right]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [real_inner_comm v, pow_two]

set_option maxHeartbeats 2000000 in
/-- The smooth-core energy identity for the negative Jacobi operator.
Both the Jacobi pairing and the second fundamental form term are evaluated
in the same chart on each integration cell. -/
theorem LinkAtlas.integral_linkJacobiAt_rough_energy (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) :
    (∑ i : Fin A.count, ∫ p in A.integrationCell i,
      Real.sqrt (linkChartMetric (A.param i) p).det *
        (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2)
      ∂(volume : Measure (Vec l))) =
    ∑ i : Fin A.count, ∫ p in A.integrationCell i,
      @dite ℝ (p ∈ (A.param i).source) (Classical.propDecidable _) (fun hp =>
        let q : (A.param i).source := ⟨p, hp⟩
        let v := (u.val ((A.param i) p)).val
        Real.sqrt (linkChartMetric (A.param i) p).det *
          (-⟪v, linkJacobiAt A u i q⟫_ℝ +
            ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i q a b, v⟫_ℝ ^ 2)
      ) (fun _ => 0) ∂(volume : Measure (Vec l)) := by
  refine (A.integral_linkFrameJet_rough_energy hsphere u).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_neg]
  apply setIntegral_congr_fun (A.measurableSet_integrationCell i)
  intro p hp
  let x := A.param i
  let D := Real.sqrt (linkChartMetric x p).det
  let v := (u.val (x p)).val
  let R := ∑ a : Fin d, ⟪v, linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ
  let S (h : p ∈ x.source) := ∑ a : Fin d, ∑ b : Fin d,
    ⟪linkSecondFormFrame A i ⟨p, h⟩ a b, v⟫_ℝ ^ 2
  let f (h : p ∈ x.source) :=
    D * (-⟪v, linkJacobiAt A u i ⟨p, h⟩⟫_ℝ + S h)
  change -(D * R) = @dite ℝ (p ∈ x.source) (Classical.propDecidable _) f (fun _ => 0)
  refine Eq.trans ?_ (@dite_eq_left _ (Classical.propDecidable _) hp.1 ℝ f (fun _ => 0)).symm
  calc
    -(D * R) = D * (-(R + S hp.1) + S hp.1) := by ring
    _ = f hp.1 := congrArg (fun t => D * (-t + S hp.1))
      (linkJacobiAt_self_pairing A u i ⟨p, hp.1⟩).symm

private noncomputable def jacobiFrameDirection (A : LinkAtlas l Γ)
    (i : Fin A.count) (p : Vec l) (a : Fin d) : Vec l :=
  ∑ b : Fin l, projectedChartCoeff (A.param i) p b a • EuclideanSpace.single b 1

private theorem chartDerivative_jacobiFrameDirection (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin d) :
    fderiv ℝ (fun q => ((A.param i) q).val) p (jacobiFrameDirection A i p a) =
      (linkTangentFiber Γ ((A.param i) p)).starProjection (EuclideanSpace.single a 1) := by
  simp only [jacobiFrameDirection, map_sum, map_smul]
  exact A.sum_projectedChartCoeff_smul_chartVector_eq_starProjection hp a

private theorem linkSecondFormFrame_eq_projection_derivative (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (p : (A.param i).source)
    (a b : Fin d) :
    let P (q : Vec l) := (sphericalNormalFiber Γ ((A.param i) q)).starProjection
    linkSecondFormFrame A i p a b =
      -(fderiv ℝ P p.val (jacobiFrameDirection A i p.val a)
        ((linkTangentFiber Γ ((A.param i) p.val)).starProjection (EuclideanSpace.single b 1))) := by
  intro P
  let x := A.param i
  have hP : DifferentiableAt ℝ P p.val :=
    (A.contDiffAt_sphericalNormalProjection hsphere p.property 1).differentiableAt (by norm_num)
  have hX (j : Fin l) : DifferentiableAt ℝ (linkChartVector x j) p.val := by
    have hx : ContDiffAt ℝ 2 (fun q => (x q).val) p.val :=
      (A.smooth_param i 2).contDiffAt (x.open_source.mem_nhds p.property)
    exact ((hx.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hzero (j : Fin l) : (fun q => P q (linkChartVector x j q)) =ᶠ[𝓝 p.val] 0 := by
    filter_upwards [x.open_source.mem_nhds p.property] with q hq
    change (sphericalNormalFiber Γ (x q)).starProjection (linkChartVector x j q) = 0
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    have hmem : linkChartVector x j q ∈ linkTangentFiber Γ (x q) := by
      rw [A.linkTangentFiber_eq_range_chartDerivative hq]
      exact ⟨EuclideanSpace.single j 1, rfl⟩
    unfold sphericalNormalFiber
    apply Submodule.le_orthogonal_orthogonal
    exact (Submodule.span_mono (Set.subset_insert _ _) : linkTangentFiber Γ (x q) ≤ _) hmem
  have hsecond (j k : Fin l) : linkSecondFormCoord A i p j k =
      -(fderiv ℝ P p.val (EuclideanSpace.single j 1) (linkChartVector x k p.val)) := by
    have heq := congrArg
      (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single j 1))
      (fderiv_clm_apply hP (hX k))
    rw [(hzero k).fderiv_eq] at heq
    simp only [fderiv_zero, Pi.zero_apply, add_apply, ContinuousLinearMap.comp_apply] at heq
    change P p.val (chartPartial j (linkChartVector x k) p.val) = _
    exact eq_neg_of_add_eq_zero_left heq.symm
  rw [← A.sum_projectedChartCoeff_smul_chartVector_eq_starProjection p.property b]
  simp only [linkSecondFormFrame, hsecond, jacobiFrameDirection, map_sum, map_smul,
    sum_apply, smul_apply, Finset.smul_sum,
    smul_neg, Finset.sum_neg_distrib, mul_smul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => smul_comm _ _ _

/-- The spherical second fundamental form on projected ambient coordinate
vectors is independent of the regular chart used to evaluate it. -/
theorem LinkAtlas.linkSecondFormFrame_eq_on_overlap (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i j : Fin A.count)
    (p : (A.param i).source) (q : (A.param j).source)
    (h : (A.param i) p.val = (A.param j) q.val) (a b : Fin d) :
    linkSecondFormFrame A i p a b = linkSecondFormFrame A j q a b := by
  let x := A.param i
  let y := A.param j
  let τ (r : Vec l) := y.symm (x r)
  have ht : x p.val ∈ y.target := by
    rw [show x p.val = y q.val from h]
    exact y.map_source q.property
  have hτ : τ p.val = q.val := by
    change y.symm (x p.val) = q.val
    rw [show x p.val = y q.val from h, y.left_inv q.property]
  have hτd : DifferentiableAt ℝ τ p.val :=
    (A.contDiffAt_transition p.property ht 1).differentiableAt (by norm_num)
  have hnear : ∀ᶠ r in 𝓝 p.val, x r ∈ y.target :=
    x.continuousAt p.property (y.open_target.mem_nhds ht)
  have hover : ∀ᶠ r in 𝓝 p.val, y (τ r) = x r :=
    hnear.mono fun _ hr => y.right_inv hr
  have hchain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Γ → F)
      (hf : DifferentiableAt ℝ (fun r : Vec l => f (y r)) q.val) :
      fderiv ℝ (fun r : Vec l => f (x r)) p.val =
        (fderiv ℝ (fun r : Vec l => f (y r)) q.val).comp (fderiv ℝ τ p.val) := by
    have hD : HasFDerivAt (fun r : Vec l => f (y r))
        (fderiv ℝ (fun r : Vec l => f (y r)) q.val) (τ p.val) := by
      rw [hτ]
      exact hf.hasFDerivAt
    exact ((hD.comp p.val hτd.hasFDerivAt).congr_of_eventuallyEq
      (hover.mono fun _ hr => congrArg f hr.symm)).fderiv
  have hchart := hchain (Subtype.val : Γ → Vec d)
    (((A.smooth_param j 1).contDiffAt (y.open_source.mem_nhds q.property)).differentiableAt
      (by norm_num))
  have hdir : fderiv ℝ τ p.val (jacobiFrameDirection A i p.val a) =
      jacobiFrameDirection A j q.val a := by
    apply A.regular_param j q.val q.property
    rw [← ContinuousLinearMap.comp_apply, ← hchart,
      chartDerivative_jacobiFrameDirection A p.property, chartDerivative_jacobiFrameDirection A q.property, h]
  have hproj := hchain (fun θ => (sphericalNormalFiber Γ θ).starProjection)
    ((A.contDiffAt_sphericalNormalProjection hsphere q.property 1).differentiableAt (by norm_num))
  rw [linkSecondFormFrame_eq_projection_derivative A hsphere,
    linkSecondFormFrame_eq_projection_derivative A hsphere]
  rw [hproj, ContinuousLinearMap.comp_apply, hdir, h]

/-- For fixed ambient frame indices, the spherical second fundamental form
descends to a continuous vector-valued function on the link. -/
theorem LinkAtlas.exists_continuous_linkSecondFormFrame (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (a b : Fin d) :
    ∃ F : Γ → Vec d, Continuous F ∧ ∀ (i : Fin A.count) (p : (A.param i).source),
      F ((A.param i) p.val) = linkSecondFormFrame A i p a b := by
  let c (θ : Γ) : Fin A.count := (A.covers θ).choose
  let q (θ : Γ) : (A.param (c θ)).source :=
    ⟨(A.param (c θ)).symm θ, (A.param (c θ)).map_target (A.covers θ).choose_spec⟩
  let F (θ : Γ) := linkSecondFormFrame A (c θ) (q θ) a b
  have hF (i : Fin A.count) (p : (A.param i).source) :
      F ((A.param i) p.val) = linkSecondFormFrame A i p a b := by
    let θ := (A.param i) p.val
    exact A.linkSecondFormFrame_eq_on_overlap hsphere (c θ) i (q θ) p
      ((A.param (c θ)).right_inv (A.covers θ).choose_spec) a b
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, hF⟩
  intro θ
  let i := c θ
  let x := A.param i
  have hi : θ ∈ x.target := (A.covers θ).choose_spec
  let g (η : x.target) : x.source := ⟨x.symm η.val, x.map_target η.property⟩
  have hg : Continuous g :=
    (x.continuousOn_symm.comp_continuous continuous_subtype_val Subtype.property).subtype_mk _
  have hcomp : Continuous fun η : x.target => linkSecondFormFrame A i (g η) a b :=
    (A.continuous_linkSecondFormFrame hsphere i a b).comp hg
  have hlocal : ContinuousWithinAt F x.target θ := by
    apply continuousOn_iff_continuous_domRestrict.mpr ?_ θ hi
    have heq : (x.target.domRestrict F) = fun η : x.target => linkSecondFormFrame A i (g η) a b := by
      funext η
      change F η.val = _
      rw [← x.right_inv η.property]
      exact hF i (g η)
    rw [heq]
    exact hcomp
  exact hlocal.continuousAt (x.open_target.mem_nhds hi)

/-- Compactness of the link bounds the Jacobi potential by a single constant
on every chart source, including the parts outside compact chart pieces. -/
theorem LinkAtlas.exists_linkJacobi_potential_pairing_bound (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : Fin A.count) (p : (A.param i).source) (v : Vec d),
      (∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i p a b, v⟫_ℝ ^ 2) ≤ C * ‖v‖ ^ 2 := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  choose F hcont hframe using fun a b : Fin d => A.exists_continuous_linkSecondFormFrame hsphere a b
  let f (θ : Γ) : ℝ := ∑ a : Fin d, ∑ b : Fin d, ‖F a b θ‖ ^ 2
  have hfc : Continuous f :=
    continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ((hcont a b).norm.pow 2)
  obtain ⟨C, hC⟩ := (isCompact_univ.image hfc).bddAbove
  refine ⟨max 0 C, le_max_left _ _, fun i p v => ?_⟩
  let θ := (A.param i) p.val
  have hbound : f θ ≤ max 0 C :=
    (hC ⟨θ, Set.mem_univ _, rfl⟩).trans (le_max_right _ _)
  calc
    _ ≤ ∑ a : Fin d, ∑ b : Fin d, ‖F a b θ‖ ^ 2 * ‖v‖ ^ 2 := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
      rw [hframe a b i p]
      calc
        _ = ‖⟪linkSecondFormFrame A i p a b, v⟫_ℝ‖ ^ 2 := by
          rw [Real.norm_eq_abs, sq_abs]
        _ ≤ (‖linkSecondFormFrame A i p a b‖ * ‖v‖) ^ 2 := by
          gcongr
          exact norm_inner_le_norm _ _
        _ = _ := mul_pow _ _ _
    _ = f θ * ‖v‖ ^ 2 := by simp only [f, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

private theorem integrableOn_weighted_chartPullback (A : LinkAtlas l Γ)
    (i : Fin A.count) (f : Γ → ℝ) (hf : Continuous f) :
    IntegrableOn (fun p => Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p))
      (A.integrationCell i) (volume : Measure (Vec l)) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let x := A.param i
  let S := A.integrationCell i
  let b := EuclideanSpace.basisFun (Fin l) ℝ
  have hS : MeasurableSet S := A.measurableSet_integrationCell i
  have hsub : S ⊆ x.source := fun _ hp => hp.1
  have hDiff : ∀ p ∈ S, MDifferentiableAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) x p :=
    fun _ hp => (A.contMDiffAt_param (hsub hp)).mdifferentiableAt (by simp)
  have hFi : Integrable f (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt := (b.toBasis.integrableOn_riemannianVolume_image_iff_of_injOn
    (I := 𝓘(ℝ, Vec l)) rfl hS (x.injOn.mono hsub) hDiff f).mp hFi.integrableOn
  rw [b.addHaar_eq_volume] at hInt
  refine hInt.congr ?_
  filter_upwards [ae_restrict_mem hS] with p hp
  have hGram : Matrix.gram ℝ (fun a => mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l))
      x p (b.toBasis a)) = linkChartMetric x p := by
    ext a c
    simp only [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, b, EuclideanSpace.basisFun_apply]
    exact A.inducedMetric_chart (hsub hp) a c
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hGram, smul_eq_mul]

set_option maxHeartbeats 2500000 in
/-- A single upward shift of the negative Jacobi operator controls the first
covariant derivative energy and the squared (L^2) norm on every smooth section. -/
theorem LinkAtlas.exists_integral_linkJacobiAt_shifted_coercive (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ shift : ℝ, 1 ≤ shift ∧ ∀ u : SmoothNormalSection A,
      (∑ i : Fin A.count, ∫ p in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) p).det *
          (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2)
        ∂(volume : Measure (Vec l))) +
      (∑ i : Fin A.count, ∫ p in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) p).det * ‖(u.val ((A.param i) p)).val‖ ^ 2
        ∂(volume : Measure (Vec l))) ≤
      ∑ i : Fin A.count, ∫ p in A.integrationCell i,
        @dite ℝ (p ∈ (A.param i).source) (Classical.propDecidable _) (fun hp =>
          let v := (u.val ((A.param i) p)).val
          Real.sqrt (linkChartMetric (A.param i) p).det *
            (shift * ‖v‖ ^ 2 - ⟪v, linkJacobiAt A u i ⟨p, hp⟩⟫_ℝ)
        ) (fun _ => 0) ∂(volume : Measure (Vec l)) := by
  classical
  obtain ⟨C, hC, hbound⟩ := A.exists_linkJacobi_potential_pairing_bound hsphere
  refine ⟨C + 1, by linarith only [hC], fun u => ?_⟩
  let V (θ : Γ) := (u.val θ).val
  have hV : Continuous V := by
    let _ := A.chartedSpace
    exact (SmoothNormalSection.contMDiff_ambient A u).continuous
  choose F hF hchart using fun a : Fin d =>
    A.exists_continuous_linkFrameJet_all_orders hsphere u 2 (fun _ => a)
  choose B hB hBc using fun a b : Fin d => A.exists_continuous_linkSecondFormFrame hsphere a b
  let R (θ : Γ) : ℝ := ∑ a : Fin d, ⟪V θ, F a θ⟫_ℝ
  let M (θ : Γ) : ℝ := ‖V θ‖ ^ 2
  let S (θ : Γ) : ℝ := ∑ a : Fin d, ∑ b : Fin d, ⟪B a b θ, V θ⟫_ℝ ^ 2
  have hR : Continuous R := continuous_finsetSum _ fun a _ => hV.inner (hF a)
  have hM : Continuous M := hV.norm.pow 2
  have hS : Continuous S := continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => ((hB a b).inner hV).pow 2
  refine le_of_eq_of_le (congrArg (· + _) (A.integral_linkFrameJet_rough_energy hsphere u)) ?_
  rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  let D (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
  let x := A.param i
  let T := A.integrationCell i
  let J (p : Vec l) : ℝ := if hp : p ∈ x.source then
    D p * ((C + 1) * M (x p) - ⟪V (x p), linkJacobiAt A u i ⟨p, hp⟩⟫_ℝ)
    else 0
  have hRchart {p : Vec l} (hp : p ∈ x.source) :
      R (x p) = ∑ a : Fin d, ⟪V (x p), linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ := by
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrArg (fun w => ⟪V (x p), w⟫_ℝ) (hchart a i p hp)
  have hSchart {p : Vec l} (hp : p ∈ x.source) :
      S (x p) = ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i ⟨p, hp⟩ a b, V (x p)⟫_ℝ ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    exact congrArg (fun w => ⟪w, V (x p)⟫_ℝ ^ 2) (hBc a b i ⟨p, hp⟩)
  have hJ : Integrable J ((volume : Measure (Vec l)).restrict T) := by
    have hcont : Continuous (fun θ => (C + 1) * M θ - (R θ + S θ)) :=
      (continuous_const.mul hM).sub (hR.add hS)
    refine (integrableOn_weighted_chartPullback A i _ hcont).congr ?_
    filter_upwards [ae_restrict_mem (A.measurableSet_integrationCell i)] with p hp
    have h := linkJacobiAt_self_pairing A u i ⟨p, hp.1⟩
    change ⟪V (x p), linkJacobiAt A u i ⟨p, hp.1⟩⟫_ℝ = _ at h
    rw [← hRchart hp.1, ← hSchart hp.1] at h
    rw [show J p = D p * ((C + 1) * M (x p) - ⟪V (x p), linkJacobiAt A u i ⟨p, hp.1⟩⟫_ℝ)
      from dite_eq_left hp.1, h]
  have hRint := integrableOn_weighted_chartPullback A i R hR
  have hMint := integrableOn_weighted_chartPullback A i M hM
  have hRn : Integrable (fun p => -(D p * R (x p))) ((volume : Measure (Vec l)).restrict T) :=
    hRint.neg
  have hRrewrite :
      (∫ p in T, D p * (∑ a : Fin d, ⟪V (x p), linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ)
        ∂(volume : Measure (Vec l))) = ∫ p in T, D p * R (x p) := by
    apply setIntegral_congr_fun (A.measurableSet_integrationCell i)
    exact fun p hp => congrArg (D p * ·) (hRchart hp.1).symm
  change -(∫ p in T, D p * (∑ a : Fin d, ⟪V (x p), linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ)
      ∂(volume : Measure (Vec l))) + (∫ p in T, D p * M (x p)) ≤ ∫ p in T, J p
  rw [hRrewrite, ← integral_neg, ← integral_add hRn hMint]
  refine integral_mono_ae (hRn.add hMint) hJ ?_
  filter_upwards [ae_restrict_mem (A.measurableSet_integrationCell i)] with p hp
  have hP : S (x p) ≤ C * M (x p) := (hSchart hp.1).symm ▸ hbound i ⟨p, hp.1⟩ (V (x p))
  have h := linkJacobiAt_self_pairing A u i ⟨p, hp.1⟩
  change ⟪V (x p), linkJacobiAt A u i ⟨p, hp.1⟩⟫_ℝ = _ at h
  rw [← hRchart hp.1, ← hSchart hp.1] at h
  rw [show J p = D p * ((C + 1) * M (x p) - ⟪V (x p), linkJacobiAt A u i ⟨p, hp.1⟩⟫_ℝ)
    from dite_eq_left hp.1, h, ← mul_neg, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  linarith only [hP]

end Schauder
