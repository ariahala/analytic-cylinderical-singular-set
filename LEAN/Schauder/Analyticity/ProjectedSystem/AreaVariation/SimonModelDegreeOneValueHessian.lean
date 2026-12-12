import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularFrameSpatialAcceleration
import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneModelSliceVelocity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighAngularGreen
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelLinkFrameStationarity

/-! # The pure degree-one label value in the nonlinear spherical-link area -/

namespace Schauder.Analyticity

open Filter Set Matrix MeasureTheory
open scoped ContDiff InnerProductSpace Topology Manifold

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {U : Set ↥(linkDegreeOneSubspace A k)}

private theorem contDiffAt_sphericalLabel_chart (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (b : ↥(linkDegreeOneSubspace A k))
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (fun z : ℝ × Vec l => linkDirection (v (z.1 • b)) (A.param i z.2)) (0,x) := by
  obtain ⟨_,_,_,_,hDir,_⟩ := hg
  have hb : (0 : ℝ) • b ∈ U := by rwa [zero_smul]
  exact ((hDir i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds ⟨hb,hx⟩)).comp (0,x)
    (f := fun z : ℝ × Vec l => (z.1 • b,z.2))
    ((contDiffAt_fst.smul (contDiffAt_const (c := b))).prodMk contDiffAt_snd)

/-- The ambient acceleration of the normalized spherical label curve. -/
noncomputable def modelDegreeOneAcceleration
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (b : ↥(linkDegreeOneSubspace A k)) (θ : Γ) : Vec d :=
  deriv (deriv (fun t : ℝ => linkDirection (v (t • b)) θ)) 0

/-- The second velocity of the actual transverse slice path is the spherical
acceleration multiplied by the physical radius. -/
theorem deriv_deriv_simonSlicePoint_degreeOne
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (B : Point n → ↥(linkDegreeOneSubspace A k)) (p : Point n) (θ : Γ) :
    deriv (deriv (fun t : ℝ =>
      (simonSlicePoint v (fun _ => 0) (fun q => (0,t • B q)) p θ).1)) 0 =
      p.1 • modelDegreeOneAcceleration v (B p) θ := by
  simp only [simonSlicePoint,ContinuousMap.zero_apply,map_zero,add_zero,zero_add]
  change deriv (fun s : ℝ => deriv (fun t : ℝ => p.1 • linkDirection (v (t • B p)) θ) s) 0 = _
  simp only [deriv_fun_const_smul_field,modelDegreeOneAcceleration]

open private hasDerivAt_timeSlice from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

/-- The second time derivative of a jointly smooth chart is smooth in its
angular parameter. -/
private theorem contDiffAt_timeAcceleration {f : ℝ × Vec l → Vec d} {x : Vec l}
    (hf : ContDiffAt ℝ ∞ f (0,x)) (m : ℕ) :
    ContDiffAt ℝ m (fun y => deriv (deriv (fun t => f (t,y))) 0) x := by
  let D (z : ℝ × Vec l) := fderiv ℝ f z (1,0)
  let D₂ (z : ℝ × Vec l) := fderiv ℝ D z (1,0)
  have hD : ContDiffAt ℝ ∞ D (0,x) := (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hD₂ : ContDiffAt ℝ m D₂ (0,x) := (hD.fderiv_right (m := m) (by simp)).clm_apply contDiffAt_const
  have hn' : ∀ᶠ z in 𝓝 ((0 : ℝ),x), ContDiffAt ℝ 1 f z :=
    (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have hDn' : ∀ᶠ z in 𝓝 ((0 : ℝ),x), ContDiffAt ℝ 1 D z :=
    (hD.of_le (by norm_num : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
  have hn := hn'.mono fun _ h => h.differentiableAt one_ne_zero
  have hDn := hDn'.mono fun _ h => h.differentiableAt one_ne_zero
  apply (hD₂.comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq
  have haxis : Tendsto (fun y : Vec l => ((0:ℝ),y)) (𝓝 x) (𝓝 (0,x)) :=
    (continuous_const.prodMk continuous_id).continuousAt
  filter_upwards [haxis hn.eventually_nhds,haxis hDn] with y hy hdy
  have ht : Tendsto (fun t : ℝ => (t,y)) (𝓝 0) (𝓝 (0,y)) := (continuous_id.prodMk continuous_const).continuousAt
  have ht' : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f (t,y) := ht hy
  have he : (fun t => deriv (fun s => f (s,y)) t) =ᶠ[𝓝 (0:ℝ)] fun t => D (t,y) :=
    ht'.mono fun _ h => (hasDerivAt_timeSlice h).deriv
  exact he.deriv_eq.trans (hasDerivAt_timeSlice hdy).deriv

/-- Every chart derivative of the actual acceleration exists at the model. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_modelDegreeOneAcceleration_chart
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (b : ↥(linkDegreeOneSubspace A k)) (i : Fin A.count) {x : Vec l}
    (hx : x ∈ (A.param i).source) (m : ℕ) :
    ContDiffAt ℝ m (fun y => modelDegreeOneAcceleration v b (A.param i y)) x :=
  contDiffAt_timeAcceleration (contDiffAt_sphericalLabel_chart hg hU h₀ b i hx) m

/-- The ambient acceleration field is smooth in the reference link atlas. -/
theorem HasSimonGaugeModelGeometry.contMDiff_modelDegreeOneAcceleration
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (b : ↥(linkDegreeOneSubspace A k)) :
    letI := A.chartedSpace
    ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 (modelDegreeOneAcceleration v b) := by
  let _ := A.chartedSpace
  intro θ
  let i := (A.covers θ).choose
  let X := A.param i
  have ht : θ ∈ X.target := (A.covers θ).choose_spec
  let p := X.symm θ
  have hp : p ∈ X.source := X.map_target ht
  let f (y : Vec l) := modelDegreeOneAcceleration v b (X y)
  have hf : ContDiffAt ℝ 1 f p := hg.contDiffAt_modelDegreeOneAcceleration_chart hU h₀ b i hp 1
  apply contMDiffAt_iff.mpr
  refine ⟨?_,?_⟩
  · apply (hf.continuousAt.comp (X.continuousAt_symm ht)).congr
    filter_upwards [X.open_target.mem_nhds ht] with y hy
    exact congrArg (modelDegreeOneAcceleration v b) (X.right_inv hy)
  · exact hf.contDiffWithinAt

/-- Second derivative of the literal constant-label relative area density.
The acceleration enters in the same chart with the inverse link metric. -/
theorem HasSimonGaugeModelGeometry.modelLabelValueDensity_acceleration
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (hv : v 0 = 0) (hk : k = l+1) (b : ↥(linkDegreeOneSubspace A k))
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    let G := linkChartMetric (A.param i) x
    let F := fun a => linkChartVector (A.param i) a x
    let H := fun a => chartPartial a (fun y => modelDegreeOneVelocity v (A.param i y) b) x
    let Z := fun a => chartPartial a (fun y => modelDegreeOneAcceleration v b (A.param i y)) x
    let C : Matrix (Fin l) (Fin l) ℝ := fun a c => ⟪F a,Z c⟫_ℝ + ⟪Z a,F c⟫_ℝ
    deriv (deriv (fun t : ℝ => simonSliceEuclideanJetDensity A v hk i x (t • b)
      (0 : Point n →L[ℝ] Vec d) 0 0 0 0 / Real.sqrt G.det)) 0 =
      deriv (deriv (fun t : ℝ => Real.sqrt (gram ℝ (fun a => F a + t • H a)).det / Real.sqrt G.det)) 0 +
        (G⁻¹*C).trace/2 := by
  intro G F H Z C
  let f (z : ℝ × Vec l) := linkDirection (v (z.1 • b)) (A.param i z.2)
  have hf := contDiffAt_sphericalLabel_chart hg hU h₀ b i hx
  have hf₀ (y : Vec l) : f (0,y) = (A.param i y).val := by simp [f,hv,linkDirection,hs _]
  have hder (y : Vec l) : deriv (fun s => f (s,y)) 0 = modelDegreeOneVelocity v (A.param i y) b := by
    have h := (hg.contDiffAt_modelLinkDirection hU h₀ (A.param i y)).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ => t • b) b 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const b
    exact (h.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ b).symm).deriv
  have hG : gram ℝ (fun a => chartPartial a (fun y => f (0,y)) x) = G := by
    simp only [hf₀]
    rfl
  have hp := (A.posDef_chartMetric hx).det_pos
  have h := relativeAngularFrameArea_acceleration (f := f) (hf.of_le (by simp)) (hG.symm ▸ hp)
  simp only [hf₀,hder] at h
  simp only [simonSliceEuclideanJetDensity_constantLabel hs]
  exact h

open private integrableOn_weighted_chartPullback from Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy

/-- The value–value Hessian of the actual spherical label vanishes after
angular integration. The affine eigenfield term cancels the curvature
contribution of the nonlinear link acceleration. -/
theorem HasSimonGaugeModelGeometry.integral_modelLabelValueDensity_hessian
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (hmin : is_minimal_spherical_link A) (hv : v 0 = 0) (hk : k = l+1)
    (b : ↥(linkDegreeOneSubspace A k)) :
    (∑ i : Fin A.count, ∫ x in A.integrationCell i,
      Real.sqrt (linkChartMetric (A.param i) x).det *
        deriv (deriv (fun t : ℝ => simonSliceEuclideanJetDensity A v hk i x (t • b)
          (0 : Point n →L[ℝ] Vec d) 0 0 0 0 / Real.sqrt (linkChartMetric (A.param i) x).det)) 0
      ∂(volume : Measure (Vec l))) = 0 := by
  classical
  obtain ⟨w,heig,_,hw⟩ := hg.exists_modelDegreeOneVelocity_eigenfield hU h₀ hv b
  let W := fun θ : Γ => (w.val θ).val
  let Acc := modelDegreeOneAcceleration v b
  let area (i : Fin A.count) (x : Vec l) (t : ℝ) :=
    Real.sqrt (gram ℝ (fun a => linkChartVector (A.param i) a x +
      t • chartPartial a (fun y => W (A.param i y)) x)).det / Real.sqrt (linkChartMetric (A.param i) x).det
  let dens (i : Fin A.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param i) x).det
  let affine (i : Fin A.count) (x : Vec l) := dens i x * deriv (deriv (area i x)) 0
  let acc (i : Fin A.count) (x : Vec l) := dens i x * modelLinkFrameAccelerationTrace A Acc i x
  have hfirst := hg.contMDiff_modelDegreeOneAcceleration hU h₀ b
  obtain ⟨f,hf,hfCell⟩ := exists_continuous_modelLinkFrameAccelerationTrace A Acc hfirst
  have hAccInt (i) : IntegrableOn (acc i) (A.integrationCell i) volume := by
    apply (integrableOn_weighted_chartPullback A i f hf).congr
    filter_upwards [ae_restrict_mem (A.measurableSet_integrationCell i)] with x hx
    exact congrArg (dens i x * ·) (hfCell i x hx.1).symm
  have hAffInt (i) : IntegrableOn (affine i) (A.integrationCell i) volume :=
    integrableOn_modelAngularNormalArea_hessian A hmin w i
  let J := (A.exists_shiftedJacobi_smoothSection hs 0 w).choose
  have hJ (θ : Γ) : (J.val θ).val = ((k : ℝ)-1) • W θ := by
    obtain ⟨i,hi⟩ := A.covers θ
    let q : (A.param i).source := ⟨(A.param i).symm θ,(A.param i).map_target hi⟩
    have he : A.param i q.val = θ := (A.param i).right_inv hi
    rw [← he]
    exact ((by simpa only [J,zero_smul,zero_sub] using
      (A.exists_shiftedJacobi_smoothSection hs 0 w).choose_spec i q) :
      (J.val ((A.param i) q.val)).val = -linkJacobiAt A w i q).trans (heig i q)
  have hAff : (∑ i, ∫ x in A.integrationCell i, affine i x) =
      ((k : ℝ)-1) * ∫ θ, ‖W θ‖^2 ∂A.riemannianVolume := by
    have h := integral_modelAngularNormalArea_hessian A hmin w
    change (∑ i, ∫ x in A.integrationCell i, affine i x) =
      ∫ θ, ⟪W θ,(J.val θ).val⟫_ℝ ∂A.riemannianVolume at h
    simpa only [hJ,real_inner_smul_right,real_inner_self_eq_norm_sq,integral_const_mul] using h
  have hA : (∑ i, ∫ x in A.integrationCell i, acc i x) =
      (l : ℝ) * -(∫ θ, ‖W θ‖^2 ∂A.riemannianVolume) := by
    have h := modelLink_integral_frame_acceleration A hmin hs Acc hfirst
    simpa only [acc,dens,Acc,modelDegreeOneAcceleration,
      hg.inner_radial_modelDegreeOneAcceleration hU h₀ hv b,hw,integral_neg,W] using h
  calc
    _ = ∑ i, ∫ x in A.integrationCell i, affine i x + acc i x := by
      refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (A.measurableSet_integrationCell i) fun x hx => ?_
      have h := hg.modelLabelValueDensity_acceleration hU h₀ hv hk b i hx.1
      simp only [hw] at h
      rw [h,mul_add]
      rfl
    _ = _ := by
      simp only [integral_add (hAffInt _) (hAccInt _),Finset.sum_add_distrib,hAff,hA]
      rw [hk,Nat.cast_add,Nat.cast_one]
      ring

end Schauder.Analyticity
