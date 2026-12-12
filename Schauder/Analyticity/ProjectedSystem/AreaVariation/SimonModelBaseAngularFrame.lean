import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationChartBasis
import Schauder.Geometry.Link.Charts.LinkTangentFiber

/-! # Radial, axial and angular model frame columns -/

namespace Schauder.Analyticity

open Matrix
open scoped InnerProductSpace

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

/-- Model cone columns in the radial, axial and angular source basis. -/
def simonModelSplitFrame (n : ℕ) (θ : Vec d) (X : Vec l →L[ℝ] Vec d) :
    Fin (n+1) ⊕ Fin l → Vec (d+n) :=
  Sum.elim (fun j => (splitCoords d n).symm ((coordDir n j).1 • θ,(coordDir n j).2))
    (fun a => (splitCoords d n).symm (X (EuclideanSpace.single a 1),0))

/-- The base and angular columns of the reference cone, in split physical
coordinates with the angular radius scaled out. -/
def simonModelBaseAngularFrame (A : LinkAtlas l Γ) (i : Fin A.count) (x : Vec l) :
    Fin (n+1) ⊕ Fin l → Vec (d+n) :=
  simonModelSplitFrame n (A.param i x).val (fderiv ℝ (fun y => (A.param i y).val) x)

/-- The radial and axial columns are orthonormal and orthogonal to the angular
columns, whose Gram matrix is the chart metric of the link. -/
theorem simonModelBaseAngularFrame_geometry (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (n : ℕ) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    let F := simonModelBaseAngularFrame (n := n) A i x
    gram ℝ (fun a => F (.inl a)) = 1 ∧
      (∀ a b, ⟪F (.inl a),F (.inr b)⟫_ℝ = 0) ∧
      gram ℝ (fun b => F (.inr b)) = linkChartMetric (A.param i) x := by
  intro F
  let θ := (A.param i x).val
  let g := linkChartMetric (A.param i) x
  have hθ : ⟪θ,θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hs _, one_pow]
  have hbase : gram ℝ (fun j => F (.inl j)) = 1 := by
    ext a b
    change ⟪(splitCoords d n).symm (_, _), (splitCoords d n).symm (_, _)⟫_ℝ = _
    rw [inner_splitCoords_symm]
    change ⟪(coordDir n a).1 • θ,(coordDir n b).1 • θ⟫_ℝ + _ = _
    simp only [real_inner_smul_left,real_inner_smul_right,hθ,Matrix.one_apply]
    induction a using Fin.cases <;> induction b using Fin.cases <;>
      simp [coordDir,radialDir,tangentDir,EuclideanSpace.inner_single_left,PiLp.single_apply,eq_comm]
  have hcross (a b) : ⟪F (.inl a),F (.inr b)⟫_ℝ = 0 := by
    change ⟪(splitCoords d n).symm (_, _),(splitCoords d n).symm (_,0)⟫_ℝ = 0
    rw [inner_splitCoords_symm]
    simp only [real_inner_smul_left,inner_zero_right,add_zero,
      A.inner_chartDerivative_radial_eq_zero hs hx,mul_zero]
  have hang : gram ℝ (fun b => F (.inr b)) = g := by
    ext a b
    change ⟪(splitCoords d n).symm (_,0),(splitCoords d n).symm (_,0)⟫_ℝ = _
    rw [inner_splitCoords_symm]
    simp only [inner_zero_left,add_zero]
    rfl
  exact ⟨hbase,hcross,hang⟩

end
end Schauder.Analyticity
