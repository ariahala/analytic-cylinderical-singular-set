import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceBaseJetVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonTripleVariationVelocity

/-! # The physical chart and variations at a constant cylinder -/

namespace Schauder.Analyticity

open Set Metric

noncomputable section

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*}

/-- Zero height and a constant gauge reconstruct the radial product over
the link with that label. -/
@[simp] theorem simonSlicePoint_zero_constGauge (v : E → NormalSection Γ)
    (a : Vec d) (b : E) (p : Point n) (θ : Γ) :
    simonSlicePoint v (fun _ => 0) (fun _ => (a,b)) p θ =
      (a + p.1 • linkDirection (v b) θ,p.2) := by
  simp [simonSlicePoint]

/-- The chart at a constant label and translation, with the same Euclidean
source coordinates as the physical Simon chart. -/
def simonConstantCylinderChart (v : E → NormalSection Γ) (hk : k = l+1)
    (i : Fin A.count) (a : Vec d) (b : E) (z : Vec (k+n)) : Vec (d+n) :=
  let w := simonEuclideanChartCoords n hk z
  (splitCoords d n).symm (simonSlicePoint v (fun _ => 0) (fun _ => (a,b)) w.1 (A.param i w.2))

set_option maxHeartbeats 400000 in
/-- The derivative of the actual constant-cylinder chart consists of the
radial direction, the axial identity, and the radius times the link derivative. -/
theorem fderiv_simonConstantCylinderChart_apply
    (v : E → NormalSection Γ) (hk : k = l+1) (i : Fin A.count) (a : Vec d) (b : E)
    (z u : Vec (k+n))
    (hΘ : DifferentiableAt ℝ (fun x => linkDirection (v b) (A.param i x))
      (simonEuclideanChartCoords n hk z).2) :
    let p := (simonEuclideanChartCoords n hk z).1
    let x := (simonEuclideanChartCoords n hk z).2
    let w := simonEuclideanChartCoords n hk u
    fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z u =
      (splitCoords d n).symm (w.1.1 • linkDirection (v b) (A.param i x) +
        p.1 • fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x w.2,w.1.2) := by
  intro p x w
  let T := simonEuclideanChartCoords n hk
  let B := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let radial := (ContinuousLinearMap.fst ℝ ℝ (Vec n)).comp B
  let axial := (ContinuousLinearMap.snd ℝ ℝ (Vec n)).comp B
  let angular := (ContinuousLinearMap.snd ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  let Θ := fun x => linkDirection (v b) (A.param i x)
  have hAngular : HasFDerivAt Θ (fderiv ℝ Θ x) (angular z) := by
    change HasFDerivAt Θ (fderiv ℝ Θ x) x
    exact hΘ.hasFDerivAt
  have hD := hAngular.comp z angular.hasFDerivAt
  have hRadial : HasFDerivAt (⇑radial) radial z := radial.hasFDerivAt
  have hAxial : HasFDerivAt (⇑axial) axial z := axial.hasFDerivAt
  have hProduct := (hRadial.smul hD).const_add a
  have hPair := hProduct.prodMk hAxial
  have h := (splitCoords d n).symm.toContinuousLinearMap.hasFDerivAt.comp z hPair
  have hf : simonConstantCylinderChart (A := A) v hk i a b =
      fun z => (splitCoords d n).symm (a + radial z • Θ (angular z),axial z) := by
    funext z
    simp only [simonConstantCylinderChart,simonSlicePoint_zero_constGauge] <;> rfl
  let D := (splitCoords d n).symm.toContinuousLinearMap.comp
    ((radial z • (fderiv ℝ Θ x).comp angular + radial.smulRight (Θ (angular z))).prod axial)
  have hChart : HasFDerivAt (simonConstantCylinderChart (A := A) v hk i a b) D z := by
    rw [hf]
    exact h
  rw [hChart.fderiv]
  change (splitCoords d n).symm (p.1 • fderiv ℝ Θ x w.2 + w.1.1 • Θ x,w.1.2) = _
  exact congrArg (fun u : Vec d => (splitCoords d n).symm (u,w.1.2)) (add_comm _ _)

section Density

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The physical Gram area of the exact constant cylinder is the deformed
link's angular area density times the conical radial weight. -/
theorem regularChartJacobian_simonConstantCylinderChart
    (v : E → NormalSection Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (i : Fin A.count) (a : Vec d) (b : E) (z : Vec (k+n))
    (hr : 0 < (simonEuclideanChartCoords n hk z).1.1)
    (hΘ : DifferentiableAt ℝ (fun y => linkDirection (v b) (A.param i y))
      (simonEuclideanChartCoords n hk z).2) :
    let p := (simonEuclideanChartCoords n hk z).1
    let x := (simonEuclideanChartCoords n hk z).2
    regularChartJacobian (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z) =
      p.1^l * regularChartJacobian (fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x) := by
  intro p x
  let D := fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z
  let L := D.comp (simonEuclideanAngularDilation n hk p.1⁻¹)
  have hCompose : L.comp (simonEuclideanAngularDilation n hk p.1) = D :=
    comp_simonEuclideanAngularDilation_inv hk hr.ne' D
  have hFrame : (fun j : Fin (k+n) => L (EuclideanSpace.single j 1)) =
      simonSliceEuclideanJetFrame A v hk i x b (0 : Point n →L[ℝ] Vec d) 0 0 0 0 := by
    funext j
    let e := EuclideanSpace.single j (1 : ℝ)
    have hInv : p.1 * p.1⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
    change D (simonEuclideanAngularDilation n hk p.1⁻¹ e) = _
    rw [fderiv_simonConstantCylinderChart_apply (A := A) v hk i a b z _ hΘ]
    change (splitCoords d n).symm
      (((simonEuclideanChartCoords n hk) (simonEuclideanAngularDilation n hk p.1⁻¹ e)).1.1 •
          linkDirection (v b) (A.param i x) + p.1 •
        fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x
          ((simonEuclideanChartCoords n hk) (simonEuclideanAngularDilation n hk p.1⁻¹ e)).2,
        ((simonEuclideanChartCoords n hk) (simonEuclideanAngularDilation n hk p.1⁻¹ e)).1.2) = _
    rw [simonEuclideanChartCoords_angularDilation_apply]
    simp only [simonSliceEuclideanJetFrame,simonSliceBaseTangent,simonSliceAngularTangent,
      zero_apply,map_zero,zero_add,add_zero,Prod.mk_add_mk,map_smul,smul_smul,hInv,one_smul]
    rfl
  have hDensity : regularChartJacobian L =
      simonSliceEuclideanJetDensity A v hk i x b (0 : Point n →L[ℝ] Vec d) 0 0 0 0 := by
    unfold regularChartJacobian simonSliceEuclideanJetDensity
    rw [hFrame]
  change regularChartJacobian D = _
  rw [← hCompose, regularChartJacobian_comp_simonEuclideanAngularDilation hk hr.le,
    hDensity,simonSliceEuclideanJetDensity_constantLabel (A := A) hs v b n hk i x]

/-- Away from the spine, a regular angular chart gives a full-rank cylinder chart. -/
theorem injective_fderiv_simonConstantCylinderChart
    (v : E → NormalSection Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (i : Fin A.count) (a : Vec d) (b : E) (z : Vec (k+n))
    (hr : 0 < (simonEuclideanChartCoords n hk z).1.1)
    (hΘ : DifferentiableAt ℝ (fun y => linkDirection (v b) (A.param i y))
      (simonEuclideanChartCoords n hk z).2)
    (hImm : Function.Injective (fderiv ℝ (fun y => linkDirection (v b) (A.param i y))
      (simonEuclideanChartCoords n hk z).2)) :
    Function.Injective (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z) := by
  let D := fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z
  have hPos : 0 < regularChartJacobian D := by
    change 0 < regularChartJacobian (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z)
    rw [regularChartJacobian_simonConstantCylinderChart (A := A) v hs hk i a b z hr hΘ]
    exact mul_pos (pow_pos hr _) (regularChartJacobian_pos _ hImm)
  rw [regularChartJacobian_eq_normDet] at hPos
  change Function.Injective D.toLinearMap
  apply LinearMap.ker_eq_bot.mp
  by_contra hKer
  exact hPos.ne' (LinearMap.normDet_eq_zero_iff_ker_ne_bot.mpr hKer)

end Density

/-- The exact set parametrized by the constant gauge at positive radius. -/
theorem image_simonSlicePoint_zero_constGauge (v : E → NormalSection Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (a : Vec d) (b : E) :
    (fun z : Point n × Γ => simonSlicePoint v (fun _ => 0) (fun _ => (a,b)) z.1 z.2) ''
      ((Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) ×ˢ (univ : Set Γ)) =
    (fun z : Vec d × Vec n => (a + z.1,z.2)) ''
      ((deformedCone (v b) \ {0}) ×ˢ (univ : Set (Vec n))) := by
  ext x
  constructor
  · rintro ⟨⟨⟨r,y⟩,θ⟩,h,rfl⟩
    have hr : 0 < r := h.1.1
    have hDir : ‖linkDirection (v b) θ‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using linkDirection_mem_sphere (v b) θ (hs θ)
    have hDir₀ : linkDirection (v b) θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hDir]; exact one_ne_zero)
    refine ⟨(r • linkDirection (v b) θ,y),⟨⟨?_,?_⟩,mem_univ _⟩,?_⟩
    · exact Or.inr ⟨r,⟨linkDirection (v b) θ,mem_range_self θ⟩,hr,rfl⟩
    · exact smul_ne_zero hr.ne' hDir₀
    · simp only [simonSlicePoint_zero_constGauge]
  · rintro ⟨⟨z,y⟩,h,rfl⟩
    rcases (show z = 0 ∨ ∃ (r : ℝ) (θ : range (linkDirection (v b))),
        0 < r ∧ z = r • θ.val from h.1.1) with hz | ⟨r,θ,hr,hz⟩
    · exact (h.1.2 (Set.mem_singleton_iff.mpr hz)).elim
    · obtain ⟨ξ,hξ⟩ := θ.property
      refine ⟨((r,y),ξ),⟨⟨hr,mem_univ _⟩,mem_univ _⟩,?_⟩
      change simonSlicePoint v (fun _ => 0) (fun _ => (a,b)) (r,y) ξ = (a+z,y)
      rw [simonSlicePoint_zero_constGauge,hz,hξ]

variable [CompactSpace Γ] {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

/-- At an exact constant cylinder the height vanishes. The physical
variation therefore has just the translation, link and transported-height terms. -/
theorem hasDerivAt_simonSlicePoint_constantCylinder
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (a : Vec d) {b : ↥(linkDegreeOneSubspace A k)} (hb : b ∈ U)
    (δh : Point n → C(Γ,Vec d)) (δg : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    (p : Point n) (θ : Γ) :
    HasDerivAt (fun t : ℝ => (splitCoords d n).symm
      (simonSlicePoint v (fun q => t • δh q) (fun q => (a,b) + t • δg q) p θ))
      ((splitCoords d n).symm ((δg p).1 + p.1 •
        fderiv ℝ (fun β => linkDirection (v β) θ) b (δg p).2 +
        linkPolarNormalTransportAt (v b) θ (δh p θ),0)) 0 := by
  simpa only [zero_add,ContinuousMap.zero_apply,map_zero] using
    hasDerivAt_simonSlicePoint_affine (fun _ => 0) δh (fun _ => (a,b)) δg hU hmodel p hb θ

end

end Schauder.Analyticity
