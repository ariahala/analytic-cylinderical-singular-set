import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.CompactAreaCovectorTaylor
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.CylHolderLipschitzDifferential

/-! # The uniform covector Taylor remainder in the cylinder Hölder norm -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff ENNReal NNReal

variable {P X Y : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A compact family of covector Taylor remainders has a uniform small
cylinder Hölder difference bound. The factor `B` is the common Hölder
size of the two input fields. -/
theorem exists_uniform_covector_taylorRemainder_cylHolder_le {K : Set P} (hK : IsCompact K)
    (e : P × X → Y) (he : ∀ p ∈ K, ContDiffAt ℝ 3 e (p,0)) :
    let J := fun p => fderiv ℝ (fun x => e (p,x))
    let Rem := fun p a => J p a - J p 0 - fderiv ℝ (J p) 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ K,
      ∀ {n : ℕ} (α : ℝ≥0) (R B D : ℝ) (u v : Point n → X),
        0 ≤ B → B < ρ → 0 ≤ D →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R v ≤ ENNReal.ofReal B →
        cylHolder α R (fun x => u x - v x) ≤ ENNReal.ofReal D →
        cylHolder α R (fun x => Rem p (u x) - Rem p (v x)) ≤ ENNReal.ofReal (3 * C * B * D) := by
  intro J Rem
  obtain ⟨C,hC,ρ,hρ,DR,hDR⟩ := exists_uniform_covector_taylorRemainder_hasFDerivAt_bound hK e he
  refine ⟨C,hC,ρ,hρ,?_⟩
  intro p hp n α R B D u v hB hBρ hD hu hv huv
  let S := closedBall (0 : X) B
  have hS : S ⊆ ball 0 ρ := closedBall_subset_ball hBρ
  have hField (f : Point n → X) (hf : cylHolder α R f ≤ ENNReal.ofReal B)
      (x : Point n) (hx : x ∈ cylinder n R) : f x ∈ S := by
    have hsup : cylSup R f ≤ ENNReal.ofReal B := (le_self_add : cylSup R f ≤ cylHolder α R f).trans hf
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖f x‖ ≤ (cylSup R f).toReal := norm_le_toReal_cylSup (hsup.trans_lt ENNReal.ofReal_lt_top) hx
      _ ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
      _ = B := ENNReal.toReal_ofReal hB
  have h := cylHolder_comp_sub_comp_le_of_lipschitz_fderiv (convex_closedBall (0 : X) B)
    (Q := Rem p) (DQ := DR p) (mul_nonneg hC hB) hC hB hD (hField u hu) (hField v hv)
    (fun x hx => (hDR p hp).1 x (hS hx))
    (fun x hx => ((hDR p hp).2.1 x (hS hx)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hC))
    (fun x hx y hy => (hDR p hp).2.2 x (hS hx) y (hS hy)) hu hv huv
  rw [show (2 * (C * B) + C * B) * D = 3 * C * B * D by ring] at h
  exact h

end Schauder.Analyticity
