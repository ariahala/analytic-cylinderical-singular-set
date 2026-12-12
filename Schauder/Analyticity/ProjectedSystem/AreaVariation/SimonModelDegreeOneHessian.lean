import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneModelEnergy
import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneModelSliceVelocity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationHessian
import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison

/-! # Degree-one velocities and energy at the model cone -/

namespace Schauder.Analyticity

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    {U : Set ↥(linkDegreeOneSubspace A k)}

/-- At zero label and height, all scaled label-gradient columns change the
actual area density exactly as transverse columns with the angular Jacobi
velocities. The identity holds for the whole affine path. -/
theorem simonSliceEuclideanJetDensity_model_labelGradient
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hk : k = l+1) (i : Fin A.count) (x : Vec l)
    (T : Point n →L[ℝ] ↥(linkDegreeOneSubspace A k)) (s : ℝ) :
    simonSliceEuclideanJetDensity A v hk i x 0 0 (s • T) 0 0 0 =
      simonSliceEuclideanJetDensity A v hk i x 0
        (s • (modelDegreeOneVelocity v (A.param i x)).comp T) 0 0 0 0 := by
  apply congrArg (fun f : Fin (k+n) → Vec (d+n) => Real.sqrt (Matrix.gram ℝ f).det)
  funext j
  simp only [simonSliceEuclideanJetFrame,simonSliceBaseTangent,modelDegreeOneVelocity,
    ContinuousLinearMap.comp_apply,smul_apply,map_smul,zero_apply,map_zero,zero_add,add_comm]

/-- The actual Gram-density Hessian in all independent scaled label-gradient
slots is the sum of the squared angular Jacobi velocities. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_deriv_modelLabelGradientDensity
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (T : Point n →L[ℝ] ↥(linkDegreeOneSubspace A k)) :
    HasDerivAt (deriv (fun s : ℝ =>
      simonSliceEuclideanJetDensity A v hk i x 0 0 (s • T) 0 0 0 /
        Real.sqrt (linkChartMetric (A.param i) x).det))
      (∑ j, ‖modelDegreeOneVelocity v (A.param i x) (T (coordDir n j))‖^2) 0 := by
  let L := modelDegreeOneVelocity v (A.param i x)
  have hproj (b : ↥(linkDegreeOneSubspace A k)) :
      (sphericalNormalFiber Γ (A.param i x)).starProjection (L b) = L b := by
    obtain ⟨w,_,_,hw⟩ := hg.exists_modelDegreeOneVelocity_eigenfield hU h₀ hv b
    apply Submodule.starProjection_eq_self_iff.mpr
    change modelDegreeOneVelocity v (A.param i x) b ∈ _
    rw [hw]
    exact (w.val (A.param i x)).property
  simp only [simonSliceEuclideanJetDensity_model_labelGradient]
  simpa only [ContinuousLinearMap.comp_apply,hproj,L] using
    hasDerivAt_deriv_simonModelTranslationDensity A hsphere v hv hk i hx (L.comp T)

/-- The relative model density with its independent scaled degree-one
gradient as the variable. -/
noncomputable def simonModelLabelGradientDensity
    (A : LinkAtlas l Γ) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hk : k = l+1) (i : Fin A.count) (x : Vec l) (T : Point n →L[ℝ] ↥(linkDegreeOneSubspace A k)) : ℝ :=
  simonSliceEuclideanJetDensity A v hk i x 0 0 T 0 0 0 / Real.sqrt (linkChartMetric (A.param i) x).det

open private second_lineDeriv_eq_fderiv_fderiv from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationHessian

private theorem analyticAt_modelLabelGradientDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ)
    (hv : v 0 = 0) (hk : k=l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    AnalyticAt ℝ (fun T : Point n →L[ℝ] E =>
      simonSliceEuclideanJetDensity A v hk i x 0 0 T 0 0 0 / Real.sqrt (linkChartMetric (A.param i) x).det) 0 := by
  apply AnalyticAt.div_const
  apply analyticAt_sqrt_gram_det (v := fun j T => simonSliceEuclideanJetFrame A v hk i x 0 0 T 0 0 0 j)
  · intro j
    let u := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
    let S := (splitCoords d n).symm
    let q := u.1.1 • linkDirection (v 0) (A.param i x)
    let f := fun y => linkDirection (v 0) (A.param i y)
    let V := fderiv ℝ (fun b => linkDirection (v b) (A.param i x)) 0
    let cq := fderiv ℝ f x u.2
    have hV := (V.comp (ContinuousLinearMap.apply ℝ E u.1)).analyticAt (0 : Point n →L[ℝ] E)
    have hpair : AnalyticAt ℝ (fun T : Point n →L[ℝ] E => (q + V (T u.1) + cq,u.1.2)) 0 :=
      ((analyticAt_const.add hV).add analyticAt_const).prod analyticAt_const
    convert (S.toContinuousLinearMap.analyticAt _).comp hpair using 1
    funext T
    simp only [simonSliceEuclideanJetFrame,simonSliceBaseTangent,simonSliceAngularTangent,
      zero_apply,map_zero,zero_add,add_zero,Prod.mk_add_mk,S,u,q,cq,V,f]
    rfl
  · exact det_gram_simonSliceEuclideanJetFrame_zero_pos hs v hv n hk i hx

private theorem inner_two_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) (c : ℝ) : ⟪c • u,c • v⟫_ℝ = c^2 * ⟪u,v⟫_ℝ := by
  rw [real_inner_smul_left,real_inner_smul_right,pow_two,mul_assoc]

/-- The mixed Gram-density Hessian in two independent scaled degree-one
gradients is their angular pointwise pairing, summed over base columns. -/
theorem HasSimonGaugeModelGeometry.fderiv_fderiv_modelLabelGradientDensity
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (T S : Point n →L[ℝ] ↥(linkDegreeOneSubspace A k)) :
    fderiv ℝ (fderiv ℝ (simonModelLabelGradientDensity A v hk i x)) 0 T S =
      ∑ j, ⟪modelDegreeOneVelocity v (A.param i x) (T (coordDir n j)),
            modelDegreeOneVelocity v (A.param i x) (S (coordDir n j))⟫_ℝ := by
  let L := modelDegreeOneVelocity v (A.param i x)
  let F := simonModelLabelGradientDensity (n := n) A v hk i x
  let H := fderiv ℝ (fderiv ℝ F) 0
  have hC : ContDiffAt ℝ 2 F 0 :=
    (analyticAt_modelLabelGradientDensity (n := n) A hsphere v hv hk i hx).contDiffAt
  have hd (Z : Point n →L[ℝ] ↥(linkDegreeOneSubspace A k)) : H Z Z = ∑ j, ‖L (Z (coordDir n j))‖^2 :=
    (second_lineDeriv_eq_fderiv_fderiv F hC Z).symm.trans
      (hg.hasDerivAt_deriv_modelLabelGradientDensity hU h₀ hv hk i hx Z).deriv
  have hp := hd (T+S)
  have hsym : H S T = H T S := hC.isSymmSndFDerivAt (by norm_num) S T
  simp only [map_add,add_apply,norm_add_sq_real,Finset.sum_add_distrib,
    ← Finset.mul_sum,hd,hsym] at hp
  change H T S = ∑ j, ⟪L (T (coordDir n j)),L (S (coordDir n j))⟫_ℝ
  linarith

open private LinkAtlas.isFiniteMeasure_riemannianVolume
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-- Integration of the actual mixed density Hessian gives the identity
metric on the degree-one coefficients in every base slot. -/
theorem HasSimonGaugeModelGeometry.integral_fderiv_fderiv_modelLabelGradientDensity
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l+1) (T S : Point n →L[ℝ] ↥(linkDegreeOneSubspace A k)) :
    (∫ θ : Γ, let i := (A.covers θ).choose
              let x := (A.param i).symm θ
              fderiv ℝ (fderiv ℝ (simonModelLabelGradientDensity A v hk i x)) 0 T S
        ∂A.riemannianVolume) = ∑ j, ⟪T (coordDir n j), S (coordDir n j)⟫_ℝ := by
  let pair (j : Fin (n+1)) (θ : Γ) :=
    ⟪modelDegreeOneVelocity v θ (T (coordDir n j)), modelDegreeOneVelocity v θ (S (coordDir n j))⟫_ℝ
  have heq (θ : Γ) :
      let i := (A.covers θ).choose
      let x := (A.param i).symm θ
      fderiv ℝ (fderiv ℝ (simonModelLabelGradientDensity A v hk i x)) 0 T S = ∑ j, pair j θ := by
    intro i x
    have ht : θ ∈ (A.param i).target := (A.covers θ).choose_spec
    rw [hg.fderiv_fderiv_modelLabelGradientDensity hU h₀ hv hk i ((A.param i).map_target ht),
      show A.param i x = θ from (A.param i).right_inv ht]
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  have hInt (j) : Integrable (pair j) A.riemannianVolume := by
    obtain ⟨w,_,_,hw⟩ := hg.exists_modelDegreeOneVelocity_eigenfield hU h₀ hv (T (coordDir n j))
    obtain ⟨z,_,_,hz⟩ := hg.exists_modelDegreeOneVelocity_eigenfield hU h₀ hv (S (coordDir n j))
    let _ := A.chartedSpace
    have hcont : Continuous (pair j) := by
      simpa only [pair,hw,hz] using (SmoothNormalSection.contMDiff_ambient A w).continuous.inner
        (SmoothNormalSection.contMDiff_ambient A z).continuous
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [heq]
  rw [integral_finsetSum _ (fun j _ => hInt j)]
  exact Finset.sum_congr rfl fun j _ => hg.integral_inner_modelDegreeOneVelocity hU h₀ hv _ _

/-- Inserting the *physical* scaled label jets into the mixed area Hessian
and integrating over the positive base gives the weak degree-one operator. -/
theorem HasSimonGaugeModelGeometry.modelLabelGradientDensity_green
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (hv : v 0 = 0) (hk : k = l+1) (B C : Point n → ↥(linkDegreeOneSubspace A k))
    (hB : ContDiff ℝ 2 B) (hC : ContDiff ℝ 1 C) (hc : HasCompactSupport C)
    (Ω : Set (Point n)) (hs : tsupport C ⊆ Ω) (hr : ∀ p ∈ Ω, 0 < p.1) :
    (∫ p in Ω, p.1^(k-1) * ∫ θ : Γ, let i := (A.covers θ).choose
                                     let x := (A.param i).symm θ
                                     fderiv ℝ (fderiv ℝ (simonModelLabelGradientDensity A v hk i x))
                                       0 (p.1 • fderiv ℝ B p) (p.1 • fderiv ℝ C p)
                                   ∂A.riemannianVolume) =
      -(∫ p in Ω, p.1^(k-1) * ⟪p.1^2 • degreeOneOp k B p,C p⟫_ℝ) := by
  have hp (p : Point n) : p.1^(k-1) * p.1^2 = p.1^(k+1) := by
    rw [← pow_add,show k-1+2=k+1 by omega]
  have hscaled (p : Point n) :
      (∑ j, ⟪(p.1 • fderiv ℝ B p) (coordDir n j),(p.1 • fderiv ℝ C p) (coordDir n j)⟫_ℝ) =
        p.1^2 * ∑ j, ⟪dirDeriv (coordDir n j) B p,dirDeriv (coordDir n j) C p⟫_ℝ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact inner_two_smul_sq (dirDeriv (coordDir n j) B p) (dirDeriv (coordDir n j) C p) p.1
  calc
    _ = ∫ p in Ω, p.1^(k+1) * ∑ j, ⟪dirDeriv (coordDir n j) B p,dirDeriv (coordDir n j) C p⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [] with p
      rw [hg.integral_fderiv_fderiv_modelLabelGradientDensity hU h₀ hv hk (p.1 • fderiv ℝ B p)
        (p.1 • fderiv ℝ C p),hscaled,← mul_assoc,hp]
    _ = _ := (degreeOne_energy_green k B C hB hC hc Ω hs hr).trans (congrArg Neg.neg (by
      apply integral_congr_ae
      filter_upwards [] with p
      have h := real_inner_smul_left (degreeOneOp k B p) (C p) (p.1^2)
      exact (congrArg (· * ⟪degreeOneOp k B p,C p⟫_ℝ) (hp p)).symm.trans
        ((mul_assoc _ _ _).trans (congrArg (p.1^(k-1) * ·) h.symm))))


/-- Angular integration of the radial, axial, and Jacobi contributions of
the actual model velocity, followed by radial integration by parts. -/
theorem HasSimonGaugeModelGeometry.modelDegreeOne_index_energy
    (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0) (hk : 1 ≤ k)
    (B : Point n → ↥(linkDegreeOneSubspace A k)) (hB : ContDiff ℝ 1 B)
    (hc : HasCompactSupport B) (hs : ∀ p ∈ tsupport B, 0 < p.1) (Ω : Set (Vec n)) :
    (∫ p in Ioi (0 : ℝ) ×ˢ Ω, p.1^(k-1) *
      ((∫ θ, ‖modelDegreeOneVelocity v θ (B p + p.1 • dirDeriv (radialDir n) B p)‖^2
          ∂A.riemannianVolume) +
        ((k : ℝ)-1) * (∫ θ, ‖modelDegreeOneVelocity v θ (B p)‖^2 ∂A.riemannianVolume) +
        ∑ i : Fin n, ∫ θ, ‖modelDegreeOneVelocity v θ (p.1 • dirDeriv (tangentDir i) B p)‖^2
          ∂A.riemannianVolume)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ω, p.1^(k+1) * ∑ j, ‖dirDeriv (coordDir n j) B p‖^2 := by
  have hnorm (u : ↥(linkDegreeOneSubspace A k)) :
      (∫ θ, ‖modelDegreeOneVelocity v θ u‖^2 ∂A.riemannianVolume) = ‖u‖^2 := by
    simpa only [real_inner_self_eq_norm_sq] using hg.integral_inner_modelDegreeOneVelocity hU h₀ hv u u
  simp only [hnorm]
  exact degreeOne_model_energy hk B hB hc hs Ω


end Schauder.Analyticity
