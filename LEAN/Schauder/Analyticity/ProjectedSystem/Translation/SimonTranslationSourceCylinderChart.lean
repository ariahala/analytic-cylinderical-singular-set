import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationAdaptedFrame
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelFrameFirstVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderFubini
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiJetSlots

/-! # Translation partial of the area density on a constant link cylinder -/

namespace Schauder.Analyticity

open Matrix Set
open scoped InnerProductSpace

noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 120000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)}

open private simonModelTranslationDensity_sq from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationHessian

/-- At a constant minimal label the density-weighted center partial only sees the radial
translation speed. The volume factor is the metric density of the deformed link. -/
theorem HasSimonGaugeModelGeometry.centerPartial_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k=l+1)
    (β : linkDegreeOneSubspace A k) (hβ : β ∈ U) (u : SmoothNormalSection A)
    (hu : isMinimalLinkGraph A u) (hvu : v β = u.val)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) (a : Point n →L[ℝ] Vec d) :
    Real.sqrt (linkChartMetric (A.param i) x).det *
      fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (β,0,0,0,0,0) (0,a,0,0,0,0) =
    Real.sqrt (linkChartMetric ((deformedLinkAtlas A u hu).param i) x).det *
      ⟪linkDirection (v β) (A.param i x),a (radialDir n)⟫_ℝ := by
  let B := deformedLinkAtlas A u hu
  let v₀ : ℝ → NormalSection (range (linkDirection u.val)) := fun _ => 0
  have hsB (θ : range (linkDirection u.val)) : ‖θ.val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hu.2.2.choose_spec.1.2.1 θ.property)
  have hxB : x ∈ (B.param i).source := (deformedLinkAtlas_source A u hu i).symm ▸ hx
  let θ := (B.param i x).val
  have hθ (y : Vec l) : linkDirection (v β) (A.param i y) = (B.param i y).val := by rw [hvu]; rfl
  have hzero (y : Vec l) : linkDirection (v₀ 0) (B.param i y) = (B.param i y).val := by
    simp [v₀, linkDirection,hsB]
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let ν := Real.sqrt (linkChartMetric (B.param i) x).det
  have hμ : 0 < μ := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  have hν : 0 < ν := Real.sqrt_pos.mpr (B.posDef_chartMetric hxB).det_pos
  let raw (t : ℝ) := simonSliceEuclideanJetDensity A v hk i x β (t • a) 0 0 0 0
  have hraw (t : ℝ) : raw t = simonSliceEuclideanJetDensity B v₀ (k := k) hk i x 0 (t • a) 0 0 0 0 := by
    suffices frame : simonSliceEuclideanJetFrame A v hk i x β (t • a) 0 0 0 0 =
        simonSliceEuclideanJetFrame B v₀ hk i x 0 (t • a) 0 0 0 0 by
      unfold raw simonSliceEuclideanJetDensity
      rw [frame]
    funext j
    simp only [simonSliceEuclideanJetFrame,simonSliceBaseTangent,simonSliceAngularTangent,
      zero_apply,map_zero,add_zero,hθ,hzero]
  let F := simonModelBaseAngularFrame (n := n) B i x
  let S := (splitCoords d n).symm
  let L : Fin (n+1) ⊕ Fin l → Vec (d+n) := Sum.elim (fun j => S (a (coordDir n j),0)) (fun _ => 0)
  have hframe (t : ℝ) : raw t = Real.sqrt (gram ℝ (fun j => F j+t • L j)).det := by
    rw [hraw]
    have he := simonModelTranslationDensity_sq B hsB v₀ rfl (k := k) hk i x (t • a)
    have hcols : (Sum.elim
        (fun j => S ((t • a) (coordDir n j) + (coordDir n j).1 • θ,(coordDir n j).2))
        (fun b : Fin l => S (fderiv ℝ (fun y => (B.param i y).val) x (EuclideanSpace.single b 1),0))) =
        fun j => F j+t • L j := by
      funext j
      cases j with
      | inl j =>
        change S ((t • a) (coordDir n j) + (coordDir n j).1 • θ, (coordDir n j).2) =
          S ((coordDir n j).1 • θ, (coordDir n j).2) + t • S (a (coordDir n j),0)
        rw [← map_smul,← map_add]
        simp only [Prod.mk_add_mk,Prod.smul_mk,smul_zero,add_zero,smul_apply,add_comm]
      | inr j => simp [F,L,simonModelBaseAngularFrame,simonModelSplitFrame,S]
    dsimp only at he
    rw [show (gram ℝ (fun j => F j+t • L j)).det = _ from congrArg (fun f => (gram ℝ f).det) hcols.symm, ← he]
    exact (Real.sqrt_sq (Real.sqrt_nonneg _)).symm
  have hr₀ : raw 0 = ν := by
    rw [hraw,zero_smul ℝ a]
    exact simonSliceEuclideanJetDensity_zero_eq_linkChartDensity (A := B) hsB v₀ rfl n hk i hxB
  have hm : Real.sqrt (gram ℝ F).det = ν := by
    simpa only [zero_smul,add_zero] using (hframe 0).symm.trans hr₀
  have hp : 0 < (gram ℝ F).det := Real.sqrt_pos.mp (hm.trans_gt hν)
  obtain ⟨hbase,hcross,hang⟩ := simonModelBaseAngularFrame_geometry B hsB n i hxB
  have hvar : modelFrameFirstVariation F L = ⟪θ,a (radialDir n)⟫_ℝ := by
    rw [modelFrameFirstVariation_baseAngular F L hbase hcross (hang.symm ▸ (B.posDef_chartMetric hxB).det_pos)]
    have hz : modelFrameFirstVariation (fun b => F (.inr b)) (fun b => L (.inr b)) = 0 := by
      simp [modelFrameFirstVariation,L]
      change ((gram ℝ (fun b => F (.inr b)))⁻¹ * (0 : Matrix (Fin l) (Fin l) ℝ)).trace = 0
      simp
    rw [hz,add_zero,Fin.sum_univ_succ]
    simp [F,L,simonModelBaseAngularFrame,simonModelSplitFrame,S,coordDir,radialDir,tangentDir,θ]
  have hrel := hasDerivAt_relativeGramArea_modelFrameFirstVariation F L hp
  rw [hvar,hm] at hrel
  have hrawD : HasDerivAt (fun t => raw t/μ) (⟪θ,a (radialDir n)⟫_ℝ * ν/μ) 0 := by
    convert (hrel.mul_const ν).div_const μ using 1
    funext t
    rw [hframe, div_mul_cancel₀ _ hν.ne']
  let J : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (β,0,0,0,0,0)
  let I : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (0,a,0,0,0,0)
  let f := simonAreaFirstJetDensity (n := n) A v hk i x
  have hpos : 0 < f J := by
    have h : f J = raw 0 / μ := by simp [f,J,raw,simonAreaFirstJetDensity,μ,zero_smul ℝ a]
    rw [h,hr₀]; exact div_pos hν hμ
  have hd := (hg.contDiffAt_simonAreaFirstJetDensity_of_pos hU hk i hx J hβ hpos).differentiableAt (by simp)
  have he : (fun t : ℝ => f (J+t • I)) = fun t => raw t / μ := by
    funext t
    simp [f,J,I,raw,μ,simonAreaFirstJetDensity]
    apply congrArg₂ (fun (h : Point n →L[ℝ] Vec d) (g : Vec l →L[ℝ] Vec d) =>
      simonSliceEuclideanJetDensity A v hk i x β (t • a) 0 0 h g / Real.sqrt (linkChartMetric (A.param i) x).det)
    all_goals
      apply ContinuousLinearMap.ext
      intro y
      exact smul_zero t
  have hray := hasDerivAt_areaJet_ray hd I
  change HasDerivAt (fun t : ℝ => f (J+t • I)) (fderiv ℝ f J I) 0 at hray
  rw [he] at hray
  change μ * fderiv ℝ f J I = ν * _
  rw [hray.unique hrawD, hθ]
  field_simp
  <;> ring

end
end Schauder.Analyticity
