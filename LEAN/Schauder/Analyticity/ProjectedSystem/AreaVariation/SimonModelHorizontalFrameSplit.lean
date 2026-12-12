import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHorizontalFrameGeometry
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelMixedFrameHessian
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationAdaptedFrame

/-! # Separating arbitrary horizontal base speeds from a normal angular deformation -/

namespace Schauder.Analyticity

open scoped InnerProductSpace

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- For the actual cone frame in Simon coordinates, the Hessian of relative
area has no mixed term between arbitrary horizontal base speeds and the
angular derivative of any smooth spherical normal field. -/
theorem deriv_deriv_modelHorizontalFrame_add (hmin : is_minimal_spherical_link A)
    (i : Fin A.count) (p : (A.param i).source) (u : SmoothNormalSection A)
    (h : Point n →L[ℝ] Vec d) :
    let θ := (A.param i p.val).val
    let X := fderiv ℝ (fun y => (A.param i y).val) p.val
    let W := fderiv ℝ (fun y => (u.val (A.param i y)).val) p.val
    let F := simonModelSplitFrame n θ X
    let area (H : Fin (n+1) ⊕ Fin l → Vec (d+n)) (t : ℝ) :=
      Real.sqrt (Matrix.gram ℝ (fun j => F j+t • H j)).det / Real.sqrt (Matrix.gram ℝ F).det
    deriv (deriv (area (simonModelBaseAngularSpeed h W))) 0 =
      deriv (deriv (area (simonModelBaseAngularSpeed h 0))) 0 +
        deriv (deriv (area (simonModelBaseAngularSpeed (0 : Point n →L[ℝ] Vec d) W))) 0 := by
  intro θ X W F area
  let sp := (splitCoords d n).symm
  let e (j : Fin l) := EuclideanSpace.single j (1:ℝ)
  let b (j : Fin (n+1)) := sp (h (coordDir n j),0)
  let a (j : Fin l) := sp (W (e j),0)
  have hs (q : Γ) : ‖q.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hmin.2.1 q.property
  obtain ⟨hf,hfx,hg⟩ := simonModelBaseAngularFrame_geometry A hs n i p.property
  have hfa (j k) : ⟪F (.inl j),a k⟫_ℝ = 0 := by
    change ⟪sp (_, _),sp (W (e k),0)⟫_ℝ = 0
    rw [inner_splitCoords_symm]
    have hz : ⟪θ,W (e k)⟫_ℝ = 0 := modelHigh_inner_radial_sectionDerivative i p.property u _
    simp only [real_inner_smul_left,hz,mul_zero,inner_zero_right,add_zero]
  have hgF : Matrix.gram ℝ (fun j => F (.inr j)) = linkChartMetric (A.param i) p.val := hg
  have hreg : 0 < (Matrix.gram ℝ (fun j => F (.inr j))).det := by
    rw [hgF]
    exact (A.posDef_chartMetric p.property).det_pos
  have hK : (Matrix.of (fun j k => ⟪F (.inr j),a k⟫_ℝ + ⟪a j,F (.inr k)⟫_ℝ)) =
      Matrix.of (fun j k => ⟪X (e j),W (e k)⟫_ℝ + ⟪W (e j),X (e k)⟫_ℝ) := by
    ext j k
    simp only [Matrix.of_apply,F,simonModelSplitFrame,Sum.elim_inr,a,sp,
      inner_splitCoords_symm,inner_zero_left,add_zero,e]
  have htrace : ((Matrix.gram ℝ (fun j => F (.inr j)))⁻¹ *
      Matrix.of (fun j k => ⟪F (.inr j),a k⟫_ℝ + ⟪a j,F (.inr k)⟫_ℝ)).trace = 0 := by
    rw [hgF,hK]
    exact modelAngularNormalStrain_trace_zero A hmin u i p
  have he := deriv_deriv_relativeArea_baseAngular_add F b a hf hfx hfa hreg htrace
  have hb : simonModelBaseAngularSpeed h (0 : Vec l →L[ℝ] Vec d) = Sum.elim b 0 := by
    funext j
    cases j <;> simp [simonModelBaseAngularSpeed,b,sp]
  have ha : simonModelBaseAngularSpeed (0 : Point n →L[ℝ] Vec d) W = Sum.elim (0 : Fin (n+1) → Vec (d+n)) a := by
    funext j
    cases j <;> simp [simonModelBaseAngularSpeed,a,sp,e]
  rw [hb,ha]
  exact he

/-- The affine contribution to the second derivative of the moving cone
area, with arbitrary horizontal base speeds and a genuine smooth normal
angular speed. Only the normal projection of the base velocities survives. -/
theorem deriv_deriv_modelHorizontalFrame_eq_index (hmin : is_minimal_spherical_link A)
    (i : Fin A.count) (p : (A.param i).source) (u : SmoothNormalSection A)
    (h : Point n →L[ℝ] Vec d) :
    let F := simonModelBaseAngularFrame (n := n) A i p.val
    let X := fderiv ℝ (fun y => (A.param i y).val) p.val
    let W := fderiv ℝ (fun y => (u.val (A.param i y)).val) p.val
    let H := simonModelBaseAngularSpeed h W
    let e (a : Fin l) := EuclideanSpace.single a (1:ℝ)
    let angular (t : ℝ) := Real.sqrt (Matrix.gram ℝ (fun j => X (e j)+t • W (e j))).det /
      Real.sqrt (linkChartMetric (A.param i) p.val).det
    deriv (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun j => F j+t • H j)).det /
      Real.sqrt (Matrix.gram ℝ F).det)) 0 =
      (∑ j, ‖(sphericalNormalFiber Γ (A.param i p.val)).starProjection (h (coordDir n j))‖^2) +
        deriv (deriv angular) 0 := by
  intro F X W H e angular
  let P := (sphericalNormalFiber Γ (A.param i p.val)).starProjection
  let area (G : Fin (n+1) ⊕ Fin l → Vec (d+n)) (t : ℝ) :=
    Real.sqrt (Matrix.gram ℝ (fun j => F j+t • G j)).det / Real.sqrt (Matrix.gram ℝ F).det
  have hs (θ : Γ) : ‖θ.val‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hmin.2.1 θ.property
  have hb : simonModelBaseAngularSpeed h (0 : Vec l →L[ℝ] Vec d) =
      Sum.elim (fun j => (splitCoords d n).symm (h (coordDir n j),0)) (fun _ => 0) := by
    funext j
    cases j <;> simp [simonModelBaseAngularSpeed]
  have hbase : deriv (deriv (area (simonModelBaseAngularSpeed h 0))) 0 =
      ∑ j, ‖P (h (coordDir n j))‖^2 := by
    rw [hb]
    exact (hasDerivAt_deriv_simonModelTranslationAdaptedFrame A hs i p.property h).deriv
  have hangle := deriv_deriv_modelAngularColumns_eq (n := n) hs i p u
  exact (deriv_deriv_modelHorizontalFrame_add hmin i p u h).trans (congrArg₂ (· + ·) hbase hangle)

end Schauder.Analyticity
