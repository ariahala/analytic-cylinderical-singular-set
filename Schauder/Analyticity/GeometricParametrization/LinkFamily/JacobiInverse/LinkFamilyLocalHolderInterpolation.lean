import Schauder.Basic
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyLocalLpAveraging
import TauCeti.Analysis.Holder.Interpolation
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Local interpolation from the height in `L²` and its highest Hölder seminorm -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped NNReal ENNReal

/-- On nested balls, each jet through order two is bounded by an arbitrarily
small multiple of the outer gradient bound and Hessian Hölder constant plus
an `L²` term. The coefficient is uniform in the function and the jet bounds. -/
theorem exists_norm_c2_jet_le_of_memLp_ball {l d : ℕ} (x₀ : Vec l) {r R : ℝ}
    (hrR : r < R) {α : ℝ≥0} (hα : 0 < α) {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u : Vec l → Vec d),
      ContDiffOn ℝ 2 u (ball x₀ R) →
      ∀ (hu₂ : MemLp u 2 ((volume : Measure (Vec l)).restrict (ball x₀ R))) (D H : ℝ≥0),
        (∀ x ∈ ball x₀ R, ‖fderiv ℝ u x‖ ≤ D) →
        HolderOnWith H α (iteratedFDeriv ℝ 2 u) (ball x₀ R) →
        ∀ x ∈ closedBall x₀ r,
          let K := η * ((D : ℝ) + (H : ℝ)) + B * ‖hu₂.toLp u‖
          ‖u x‖ ≤ K ∧ ‖fderiv ℝ u x‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ K := by
  let s := (r + R) / 2
  have hrs : r < s := by dsimp [s]; linarith only [hrR]
  have hsR : s < R := by dsimp [s]; linarith only [hrR]
  obtain ⟨q, hq, hq₁, hqη⟩ := Real.exists_pos_le_one_mul_rpow_le 3
    (show (0 : ℝ) < (α : ℝ) from hα) hη
  let t := min q ((s - r) / 4)
  have ht : 0 < t := lt_min hq (div_pos (sub_pos.mpr hrs) (by norm_num))
  have htq : t ≤ q := min_le_left _ _
  have ht₁ : t ≤ 1 := htq.trans hq₁
  have hrt : r + 2 * t < s := by
    have hb : t ≤ (s - r) / 4 := min_le_right _ _
    linarith only [hb, hrs]
  have htη : 3 * t ^ (α : ℝ) ≤ η :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htq α.coe_nonneg) (by norm_num)).trans hqη
  let A : ℝ := 2 / t ^ 2
  have ht2 : 0 < t ^ 2 := sq_pos_of_pos ht
  have hA : 0 < A := div_pos (by norm_num) ht2
  have ht21 : t ^ 2 ≤ t := by
    simpa only [pow_two, mul_one] using mul_le_mul_of_nonneg_left ht₁ ht.le
  have hA₁ : 1 ≤ A := (le_div_iff₀ ht2).mpr (by linarith only [ht21, ht₁])
  have hAinv : 1 / t ≤ A := (div_le_div_iff₀ ht ht2).mpr (by linarith only [ht21, ht])
  let δ := min ((R - s) / 2) (η / A)
  have hδ : 0 < δ := lt_min (half_pos (sub_pos.mpr hsR)) (div_pos hη hA)
  have hsδ : s + δ ≤ R := by
    have hb : δ ≤ (R - s) / 2 := min_le_left _ _
    linarith only [hb, hsR]
  have hAδ : A * δ ≤ η := by
    have hb : δ ≤ η / A := min_le_right _ _
    simpa only [mul_comm A δ] using (le_div_iff₀ hA).mp hb
  let V := (volume (ball (0 : Vec l) δ)).toReal ^ (1 / 2 : ℝ)
  have hV : 0 < V := Real.rpow_pos_of_pos (ENNReal.toReal_pos
    (measure_ball_pos (volume : Measure (Vec l)) 0 hδ).ne'
    (measure_ball_ne_top (μ := (volume : Measure (Vec l))))) _
  refine ⟨A * V⁻¹, mul_pos hA (inv_pos.mpr hV), ?_⟩
  intro u hu hu₂ D H hD hH x hx
  let L : ℝ := ‖hu₂.toLp u‖
  let M : ℝ := V⁻¹ * L + (D : ℝ) * δ
  have hM₀ : 0 ≤ M := by dsimp only [M, L]; positivity
  have hsub : ball x₀ s ⊆ ball x₀ R := ball_subset_ball hsR.le
  have hLip : LipschitzOnWith D u (ball x₀ R) :=
    (convex_ball x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun y hy => (hu.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num))
      (fun y hy => NNReal.coe_le_coe.mp (hD y hy))
  have hM : ∀ y ∈ ball x₀ s, ‖u y‖ ≤ M := by
    intro y hy
    have hball : ball y δ ⊆ ball x₀ R := by
      intro z hz
      apply mem_ball.mpr
      have hzy := mem_ball.mp hz
      have hyx := mem_ball.mp hy
      linarith only [dist_triangle z y x₀, hzy, hyx, hsδ]
    have hb : ‖u y‖ ≤ ((volume (ball y δ)).toReal ^ (1 / 2 : ℝ))⁻¹ * ‖hu₂.toLp u‖ + (D : ℝ) * δ := by
      exact norm_le_mul_norm_toLp_add_of_lipschitzOnWith_ball hδ hball hu₂ (hLip.mono hball)
    rw [Measure.addHaar_ball_center] at hb
    exact hb
  have hclosed : closedBall x (2 * t) ⊆ ball x₀ s := by
    intro y hy
    apply mem_ball.mpr
    have hyx := mem_closedBall.mp hy
    have hxx₀ := mem_closedBall.mp hx
    linarith only [dist_triangle y x x₀, hyx, hxx₀, hrt]
  have hx' : x ∈ ball x₀ s := closedBall_subset_ball hrs hx
  have ht_double : t ≤ 2 * t := by linarith only [ht]
  have hD₁ := (hH.mono hsub).norm_fderiv_le_of_contDiffOn isOpen_ball hu hsub hM ht
    ((closedBall_subset_closedBall ht_double).trans hclosed)
  have hD₂ := (hH.mono hsub).norm_iteratedFDeriv_two_le_of_contDiffOn
    isOpen_ball hu hsub hM ht hclosed
  have hrem : (H : ℝ) * t ^ (1 + (α : ℝ)) ≤ (3 * t ^ (α : ℝ)) * (H : ℝ) := by
    rw [Real.rpow_add ht, Real.rpow_one]
    have he : t ≤ 3 := ht₁.trans (by norm_num)
    calc
      _ = t * (t ^ (α : ℝ) * (H : ℝ)) := by ring
      _ ≤ 3 * (t ^ (α : ℝ) * (H : ℝ)) := mul_le_mul_of_nonneg_right he (by positivity)
      _ = _ := by ring
  have hupper : A * M + (3 * t ^ (α : ℝ)) * (H : ℝ) ≤
      η * ((D : ℝ) + (H : ℝ)) + (A * V⁻¹) * L := by
    calc
      _ = (A * δ) * (D : ℝ) + (3 * t ^ (α : ℝ)) * (H : ℝ) + (A * V⁻¹) * L := by
        dsimp only [M]
        ring
      _ ≤ η * (D : ℝ) + η * (H : ℝ) + (A * V⁻¹) * L :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_right hAδ D.coe_nonneg)
          (mul_le_mul_of_nonneg_right htη H.coe_nonneg)) le_rfl
      _ = _ := by ring
  refine ⟨(hM x hx').trans ?_, hD₁.trans ?_, hD₂.trans ?_⟩
  · apply le_trans _ hupper
    have hMA : M ≤ A * M := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hA₁ hM₀
    exact hMA.trans (le_add_of_nonneg_right (by positivity))
  · apply le_trans _ hupper
    have hfirst : M / t ≤ A * M := by
      rw [div_eq_mul_inv, mul_comm M]
      simpa only [one_div] using mul_le_mul_of_nonneg_right hAinv hM₀
    exact add_le_add hfirst hrem
  · apply le_trans _ hupper
    dsimp only [A]
    apply le_of_eq
    simp only [div_eq_mul_inv]
    ring

end Schauder.Analyticity
