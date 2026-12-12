import Schauder.Analysis.Holder.CylinderHolderBound
import TauCeti.Analysis.Holder.Normed

/-! # Bounded Hölder fields on the positive cylinder with its joint distance -/

namespace Schauder.Analyticity
open TauCeti
open scoped ENNReal NNReal
noncomputable section

/-- The open cylinder with the manuscript's sum metric in radius and spine. -/
abbrev JointCylinder (n : ℕ) (R : ℝ) := {p : WithLp 1 (Point n) // p.ofLp ∈ cylinder n R}

namespace JointCylinder
variable {n : ℕ} {R : ℝ}

/-- The base point in the original cylinder coordinates. -/
abbrev point (p : JointCylinder n R) : Point n := p.val.ofLp

/-- Equip a positive-cylinder point with the sum metric. -/
def ofMem (p : Point n) (hp : p ∈ cylinder n R) : JointCylinder n R := ⟨WithLp.toLp 1 p,hp⟩

theorem dist_eq (p q : JointCylinder n R) : dist p q = jointDist p.point q.point := by
  change dist p.val q.val = _
  rw [WithLp.prod_dist_eq_add (by simp : (0:ℝ) < (1:ℝ≥0∞).toReal)]
  simp [jointDist,dist_eq_norm]

end JointCylinder

variable {n : ℕ} {R : ℝ} {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem holderWith_of_joint_bound {u : Point n → E} {B : ℝ≥0}
    (hB : ∀ p q : JointCylinder n R, ‖u p.point - u q.point‖ ≤ B * (jointDist p.point q.point)^(α:ℝ)) :
    HolderWith B α (fun p : JointCylinder n R => u p.point) := by
  intro p q
  rw [edist_nndist,edist_nndist,← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,← ENNReal.coe_mul,
    ENNReal.coe_le_coe]
  change (nndist (u p.point) (u q.point)) ≤ _
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_mul,NNReal.coe_rpow,coe_nndist,coe_nndist,dist_eq_norm,JointCylinder.dist_eq]
  exact hB p q

/-- Restrict a finite manuscript Hölder field to the open cylinder. The
bound is independent of the radius and the positive Hölder exponent. -/
theorem exists_jointCylinderHolder_of_bound (hα : 0 < α) (u : Point n → E) (B : ℝ≥0)
    (hu : cylHolder α R u ≤ B) :
    ∃ v : HolderSpace α (JointCylinder n R) E,
      (∀ p, v p = u p.point) ∧ ‖v‖ ≤ 2*(B:ℝ) := by
  have hfin := hu.trans_lt ENNReal.coe_lt_top
  have hreal : (cylHolder α R u).toReal ≤ (B:ℝ) := by
    simpa using ENNReal.toReal_mono (by simp : (B : ℝ≥0∞) ≠ ⊤) hu
  have sup (p : JointCylinder n R) : ‖u p.point‖ ≤ B := by
    have he : ENNReal.ofReal ‖u p.point‖ ≤ (B : ℝ≥0∞) :=
      (le_iSup (fun q : cylinder n R => ENNReal.ofReal ‖u q.val‖) ⟨p.point,p.property⟩).trans
        ((le_self_add : cylSup R u ≤ cylHolder α R u).trans hu)
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.coe_toReal] using
      ENNReal.toReal_mono ENNReal.coe_ne_top he
  have hv : HolderWith B α (fun p : JointCylinder n R => u p.point) := by
    apply holderWith_of_joint_bound
    intro p q
    exact (norm_sub_le_cylHolder_mul_on hfin p.property q.property).trans
      (mul_le_mul_of_nonneg_right hreal (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))
  let c := BoundedContinuousFunction.mkOfBound ⟨_,hv.continuous hα⟩ (B+B) (fun p q => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (sup p) (sup q)))
  let v := HolderSpace.ofBoundedContinuousFunction c (show MemHolder α c from ⟨B,hv⟩)
  refine ⟨v,fun _ => rfl,?_⟩
  exact (HolderSpace.norm_le_of_norm_le_of_holderWith (M := (B:ℝ)) B.coe_nonneg sup (f := v) hv).trans_eq
    (by rw [two_mul])

/-- Use an intrinsic Hölder field as a manuscript cylinder field.
The bound only uses its prescribed values on the positive cylinder. -/
theorem cylHolder_le_of_jointCylinderHolder (v : HolderSpace α (JointCylinder n R) E) (u : Point n → E)
    (hu : ∀ p : JointCylinder n R, u p.point = v p) :
    cylHolder α R u ≤ ENNReal.ofReal (2*‖v‖) := by
  have h := cylHolder_le_of_pointwise α R u ‖v‖₊ ‖v‖₊ (fun p hp => by
    rw [show u p = _ from hu (JointCylinder.ofMem p hp)]
    exact v.norm_apply_le _ ) (fun p hp q hq => by
      have hv := v.holderWith_nnnorm.dist_le (JointCylinder.ofMem p hp) (JointCylinder.ofMem q hq)
      rw [dist_eq_norm,JointCylinder.dist_eq,←hu,←hu] at hv
      exact hv)
  apply h.trans_eq
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  simp [two_mul]

end
end Schauder.Analyticity
