import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneModelLinkVelocity
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonSliceRegularImage
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessNormalizedSlice
import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison

/-! # The degree-one velocity and acceleration of the model slice -/

namespace Schauder.Analyticity

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    {U : Set ↥(linkDegreeOneSubspace A k)}

/-- At a fixed angle the actual spherical parametrization is smooth in the label. -/
theorem HasSimonGaugeModelGeometry.contDiffAt_modelLinkDirection
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (θ : Γ) :
    ContDiffAt ℝ ∞ (fun a => linkDirection (v a) θ) 0 := by
  obtain ⟨_,_,_,_,hd,_⟩ := hg
  obtain ⟨i,hi⟩ := A.covers θ
  let x := (A.param i).symm θ
  have hx := (A.param i).map_target hi
  have he : A.param i x = θ := (A.param i).right_inv hi
  rw [← he]
  have hAt : ((0 : ↥(linkDegreeOneSubspace A k)), x) ∈ U ×ˢ (A.param i).source := ⟨h₀,hx⟩
  have hpair : ContDiffAt ℝ ∞ (fun a : ↥(linkDegreeOneSubspace A k) => (a,x)) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((hd i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds hAt)).comp 0
    (f := fun a : ↥(linkDegreeOneSubspace A k) => (a,x)) hpair

/-- The model velocity realizes the given parameter as a smooth Jacobi
eigenfield with exactly that order-zero Hilbert jet. -/
theorem HasSimonGaugeModelGeometry.exists_modelDegreeOneVelocity_eigenfield
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0) (b : ↥(linkDegreeOneSubspace A k)) :
    ∃ w : SmoothNormalSection A, satisfies_link_eigen_equation A ((k : ℝ)-1) w ∧
      (smoothLinkSobolev A hsphere 0 w).val = b.val ∧
      ∀ θ, modelDegreeOneVelocity v θ b = (w.val θ).val := by
  have hd (θ : Γ) := (hg.contDiffAt_modelLinkDirection hU h₀ θ).differentiableAt (by simp)
  obtain ⟨_,_,_,_,_,_,V,hVeq,hVrest⟩ := hg
  subst v
  exact normalizedFamily_modelDegreeOneVelocity_eigenfield (annularChartCover A) hsphere
    _ V hv hVrest.1 hd b

/-- The degree-one velocity preserves the angular L² inner product. -/
theorem HasSimonGaugeModelGeometry.integral_inner_modelDegreeOneVelocity
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0) (b c : ↥(linkDegreeOneSubspace A k)) :
    (∫ θ, ⟪modelDegreeOneVelocity v θ b, modelDegreeOneVelocity v θ c⟫_ℝ ∂A.riemannianVolume) =
      ⟪b,c⟫_ℝ := by
  obtain ⟨w,_,hw,hwθ⟩ := hg.exists_modelDegreeOneVelocity_eigenfield hU h₀ hv b
  obtain ⟨z,_,hz,hzθ⟩ := hg.exists_modelDegreeOneVelocity_eigenfield hU h₀ hv c
  simp only [hwθ,hzθ,← inner_smoothLinkSobolev_zero A hsphere,hw,hz]
  rfl

/-- Along a degree-one variation of the genuine slice parametrization its
velocity at the model is the angular Jacobi field times the radius. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_simonSlicePoint_degreeOne
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U)
    (B : Point n → ↥(linkDegreeOneSubspace A k)) (p : Point n) (θ : Γ) :
    HasDerivAt (fun t : ℝ => simonSlicePoint v (fun _ => 0) (fun q => (0,t • B q)) p θ)
      (p.1 • modelDegreeOneVelocity v θ (B p),0) 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • B p) (B p) 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (B p)
  have h := ((hg.contDiffAt_modelLinkDirection hU h₀ θ).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (zero_smul ℝ (B p)).symm
  simpa only [simonSlicePoint,modelDegreeOneVelocity,ContinuousMap.zero_apply,map_zero,add_zero,zero_add,Pi.smul_apply,Function.comp_apply] using!
    (h.const_smul p.1).prodMk (hasDerivAt_const 0 p.2)

/-- The spatial derivative of the degree-one normal velocity splits into
the radial value term and the derivative of its coefficient. -/
theorem dirDeriv_modelDegreeOne_normal_velocity
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (B : Point n → ↥(linkDegreeOneSubspace A k)) {p : Point n}
    (hB : DifferentiableAt ℝ B p) (θ : Γ) (e : Point n) :
    dirDeriv e (fun q => q.1 • modelDegreeOneVelocity v θ (B q)) p =
      modelDegreeOneVelocity v θ (e.1 • B p + p.1 • dirDeriv e B p) := by
  let L := modelDegreeOneVelocity v θ
  have h := congrArg (fun T : Point n →L[ℝ] Vec d => T e)
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul (L.hasFDerivAt.comp p hB.hasFDerivAt)).fderiv
  change _ = L _
  rw [map_add,map_smul,map_smul,add_comm]
  exact h

/-- The radial component of the acceleration of a spherical curve is the
negative squared speed. This is the curvature correction to its affine
ambient second variation. -/
private theorem inner_acceleration_of_sphere_curve {F : ℝ → Vec d}
    (hF : ContDiffAt ℝ 2 F 0) (hunit : ∀ t, ‖F t‖ = 1) :
    ⟪F 0,deriv (deriv F) 0⟫_ℝ = -‖deriv F 0‖^2 := by
  have hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ F t :=
    (hF.eventually (by norm_num)).mono fun t ht => ht.differentiableAt (by norm_num)
  have horth : (fun t => ⟪F t,deriv F t⟫_ℝ) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [hdiff] with t ht
    have h := (ht.hasDerivAt.inner ℝ ht.hasDerivAt).deriv
    have he : (fun t => ⟪F t,F t⟫_ℝ) = fun _ => (1 : ℝ) := by
      funext x
      rw [real_inner_self_eq_norm_sq,hunit,one_pow]
    rw [show (fun x => ⟪F x,F x⟫_ℝ) = _ from he,deriv_const] at h
    rw [real_inner_comm (deriv F t) (F t)] at h
    calc
      _ = ⟪deriv F t,F t⟫_ℝ := real_inner_comm _ _
      _ = 0 := by linarith
  have ha : DifferentiableAt ℝ (deriv F) 0 :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiffAt_const (c := (1 : ℝ)))).differentiableAt one_ne_zero
  have h := ((hF.differentiableAt (by norm_num)).hasDerivAt.inner ℝ ha.hasDerivAt).deriv
  rw [horth.deriv_eq,deriv_const,real_inner_self_eq_norm_sq] at h
  linarith

/-- The radial part of the acceleration of the actual normalized label
curve is precisely the negative squared pointwise Jacobi velocity. -/
theorem HasSimonGaugeModelGeometry.inner_radial_modelDegreeOneAcceleration
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (b : ↥(linkDegreeOneSubspace A k)) (θ : Γ) :
    ⟪θ.val,deriv (deriv (fun t : ℝ => linkDirection (v (t • b)) θ)) 0⟫_ℝ =
      -‖modelDegreeOneVelocity v θ b‖^2 := by
  let F := fun t : ℝ => linkDirection (v (t • b)) θ
  have hd := hg.contDiffAt_modelLinkDirection hU h₀ θ
  have hline : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const b
  have hd' : ContDiffAt ℝ 2 (fun a => linkDirection (v a) θ) ((0 : ℝ) • b) := by
    rw [zero_smul]
    exact hd.of_le (by norm_num)
  have hF : ContDiffAt ℝ 2 F 0 := hd'.comp 0 (f := fun t : ℝ => t • b) (contDiffAt_id.smul (contDiffAt_const (c := b)))
  have hder : deriv F 0 = modelDegreeOneVelocity v θ b :=
    ((hd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
      (zero_smul ℝ b).symm).deriv
  have he : F 0 = θ.val := by simp [F,hv,linkDirection,hsphere θ]
  have hc := inner_acceleration_of_sphere_curve hF (fun t => by
    simpa only [Metric.mem_sphere,dist_zero_right] using linkDirection_mem_sphere (v (t • b)) θ (hsphere θ))
  rwa [he,hder] at hc

end Schauder.Analyticity
