import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelSliceVelocity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelAffineAreaEnergy
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelNormalIndexEnergy

/-! # The mixed Gram Hessian on the actual Simon slice velocity -/

namespace Schauder.Analyticity
open MeasureTheory Set
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
open scoped InnerProductSpace ContDiff
noncomputable section
variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

private def projectedTranslationC (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) : Vec d →L[ℝ] C(Γ,Vec d) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let F : Vec d →ₗ[ℝ] C(Γ,Vec d) := {
    toFun := fun a => ⟨fun θ => (sphericalNormalFiber Γ θ).starProjection a,
      (SmoothNormalSection.contMDiff_ambient A (linkTranslationSection A hs a)).continuous⟩
    map_add' := fun u w => ContinuousMap.ext (fun θ => (sphericalNormalFiber Γ θ).starProjection.map_add u w)
    map_smul' := fun c u => ContinuousMap.ext (fun θ => (sphericalNormalFiber Γ θ).starProjection.map_smul c u) }
  exact F.toContinuousLinearMap

private def degreeOneC (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0) : linkDegreeOneSubspace A k →L[ℝ] C(Γ,Vec d) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ := finiteDimensional_linkDegreeOneSubspace A hs k
  let F : linkDegreeOneSubspace A k →ₗ[ℝ] C(Γ,Vec d) := {
    toFun := fun b => ⟨fun θ => modelDegreeOneVelocity v θ b, by
      simp_rw [hg.modelDegreeOneVelocity_eq_section hU h₀ hv]
      exact (SmoothNormalSection.contMDiff_ambient A _).continuous⟩
    map_add' := fun u w => ContinuousMap.ext (fun θ => (modelDegreeOneVelocity v θ).map_add u w)
    map_smul' := fun c u => ContinuousMap.ext (fun θ => (modelDegreeOneVelocity v θ).map_smul c u) }
  exact F.toContinuousLinearMap

private def normalVelocityC (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d)) (x : Point n) : C(Γ,Vec d) :=
  projectedTranslationC A hs (a x) + x.1 • degreeOneC hg hU h₀ hv (b x) + H x

omit [CompactSpace Γ] in
private theorem normalVelocityC_apply (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (hv : v 0 = 0) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ x θ, H x θ = ((h x).val θ).val) (x : Point n) (θ : Γ) :
    normalVelocityC hg hU h₀ hv a b H x θ = (sphericalNormalFiber Γ θ).starProjection (simonModelPhysicalVelocity a b H v x θ) := by
  let P := (sphericalNormalFiber Γ θ).starProjection
  change P (a x) + x.1 • modelDegreeOneVelocity v θ (b x) + H x θ = P (a x + x.1 • modelDegreeOneVelocity v θ (b x) + H x θ)
  rw [hH x θ,hg.modelDegreeOneVelocity_eq_section hU h₀ hv (b x) θ,P.map_add,P.map_add,P.map_smul]
  rw [Submodule.starProjection_eq_self_iff.mpr ((h x).val θ).property,
    Submodule.starProjection_eq_self_iff.mpr ((simonModelDegreeOneSection A hs (b x)).val θ).property]

private theorem normalVelocityC_jet (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U)
    (hv : v 0 = 0) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ x θ, H x θ = ((h x).val θ).val) (x : Point n) :
    linkContinuousJetL A (normalVelocityC hg hU h₀ hv a b H x) =
      (smoothLinkSobolev A hs 0 (simonModelNormalSection A hs (a x) (b x) (h x) x.1)).val := by
  apply linkContinuousJetL_eq_smoothLinkSobolev A hs
  intro θ
  rw [normalVelocityC_apply hg hU h₀ hv a b H h hH]
  have he := hg.projected_deriv_simonSlicePoint_model hU h₀ hv a b H h hH x θ
  rw [(hg.hasDerivAt_simonSlicePoint_model hU h₀ hv a b H x θ).deriv] at he
  exact he

private theorem continuous_projected_speed (Y : Point n → Γ → Vec d) (N : Point n → C(Γ,Vec d))
    (hNY : ∀ x θ, N x θ = (sphericalNormalFiber Γ θ).starProjection (Y x θ)) (p z : Point n)
    (hY : ∀ θ, DifferentiableAt ℝ (fun x => Y x θ) p) (hdN : DifferentiableAt ℝ N p) :
    Continuous (fun θ => (sphericalNormalFiber Γ θ).starProjection (dirDeriv z (fun x => Y x θ) p)) := by
  apply (dirDeriv z N p).continuous.congr
  intro θ
  let L := (sphericalNormalFiber Γ θ).starProjection
  let e := (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d)
  have eq : e ∘ N = L ∘ fun x => Y x θ := funext fun x => hNY x θ
  have h1 := (e.hasFDerivAt.comp p hdN.hasFDerivAt).fderiv
  rw [eq,(L.hasFDerivAt.comp p (hY θ).hasFDerivAt).fderiv] at h1
  exact (congrArg (fun D : Point n →L[ℝ] Vec d => D z) h1).symm

private theorem combine_modelIndex_weights (m r c b g q : ℝ) (hr : r ≠ 0) :
    m * (g + (c * b + (r^2)⁻¹ * q)) = m * (g + (r^2)⁻¹ * (c * r * r * b + q)) := by
  field_simp [hr]

/-- The affine Hessian of the physical slice at a positive base point is
the full (base and angular) Jacobi index of its actual normal velocity. -/
theorem HasSimonGaugeModelGeometry.weighted_mixedGramHessian_eq_normalIndex
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ x θ, H x θ = ((h x).val θ).val)
    (hh : ∀ x, is_high_link_section A k (smoothLinkSobolev A hs 0 (h x))) (p : Point n) (hp : 0 < p.1)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hd : DifferentiableAt ℝ H p) :
    let Y := simonModelPhysicalVelocity a b H v
    let Z := fun θ => fderiv ℝ (fun x => Y x θ) p
    let W := simonModelDividedNormalSection A hs (b p) (h p) p.1
    p.1^(k-1) * (∑ i : Fin A.count, ∫ x in A.integrationCell i, Real.sqrt (linkChartMetric (A.param i) x).det *
      simonModelMixedGramHessian A Z W i x ∂(volume : Measure (Vec l))) = simonConeNormalIndexDensity A hs a b h p := by
  intro Y Z W
  let T := projectedTranslationC A hs
  let B := degreeOneC hg hU h₀ hv
  let N := normalVelocityC hg hU h₀ hv a b H
  have hr : DifferentiableAt ℝ (fun x : Point n => x.1) p := differentiableAt_fst
  have hdN : DifferentiableAt ℝ N p := by
    change DifferentiableAt ℝ (fun x : Point n => T (a x) + x.1 • B (b x) + H x) p
    have ha' : DifferentiableAt ℝ (fun x => T (a x)) p := T.differentiableAt.comp p ha
    have hb' : DifferentiableAt ℝ (fun x => B (b x)) p := B.differentiableAt.comp p hb
    exact (ha'.add (hr.smul hb')).add hd
  have hY (θ : Γ) : DifferentiableAt ℝ (fun x => Y x θ) p := by
    let V := modelDegreeOneVelocity v θ
    let E := (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d)
    change DifferentiableAt ℝ (fun x : Point n => a x + x.1 • V (b x) + E (H x)) p
    have hb' : DifferentiableAt ℝ (fun x => V (b x)) p := V.differentiableAt.comp p hb
    have hh' : DifferentiableAt ℝ (fun x => E (H x)) p := E.differentiableAt.comp p hd
    exact (ha.add (hr.smul hb')).add hh'
  have hNY := normalVelocityC_apply hg hU h₀ hv a b H h hH
  have hNZ := normalVelocityC_jet hg hU h₀ hv a b H h hH
  have hZ (j : Fin (n+1)) : Continuous (fun θ : Γ => (sphericalNormalFiber Γ θ).starProjection (Z θ (coordDir n j))) :=
    continuous_projected_speed Y N hNY p (coordDir n j) hY hdN
  have hsplit := integral_simonModelMixedGramHessian A hs hmin Z hZ (b p) (h p) (hh p) p.1
  dsimp only at hsplit
  rw [show (∑ i : Fin A.count, ∫ x in A.integrationCell i, Real.sqrt (linkChartMetric (A.param i) x).det *
      simonModelMixedGramHessian A Z W i x ∂(volume : Measure (Vec l))) = _ from hsplit]
  have hj (j : Fin (n+1)) := integral_projected_modelBaseSpeed A Y N hNY p (coordDir n j) hY hdN
  have hfun : (fun x => linkContinuousJetL A (N x)) = (fun x => (smoothLinkSobolev A hs 0 (simonModelNormalSection A hs (a x) (b x) (h x) x.1)).val) := funext hNZ
  rw [hfun] at hj
  have hpair := simonModelNormalSection_angular_pairing A hs hmin hk (a p) (a p) (b p) (b p) (h p) (h p)
    (hh p) (hh p) p.1 p.1
  dsimp only at hpair
  simp only [simonConeNormalIndexDensity,hpair,real_inner_self_eq_norm_sq]
  change p.1^(k-1) * ((∑ j, ∫ θ, ‖(sphericalNormalFiber Γ θ).starProjection
    (dirDeriv (coordDir n j) (fun x => Y x θ) p)‖^2 ∂A.riemannianVolume) + _) = _
  simp_rw [hj]
  exact combine_modelIndex_weights _ _ _ _ _ _ hp.ne'

end
end Schauder.Analyticity
