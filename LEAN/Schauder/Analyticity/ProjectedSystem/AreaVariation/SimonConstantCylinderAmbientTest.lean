import Mathlib.Analysis.InnerProductSpace.Calculus
import Schauder.Basic

/-! # Ambient realization of separated transverse cylinder tests -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {d n : ℕ}

/-- Pull back a separated test through the radius and normalized transverse
position of the translated cylinder, with zero component along the spine. -/
def constantCylinderAmbientTest (a : Vec d) (φ : Point n → ℝ) (W : Vec d → Vec d)
    (z : Vec d × Vec n) : Vec d × Vec n :=
  (φ (‖z.1 - a‖, z.2) • W (‖z.1 - a‖⁻¹ • (z.1 - a)), 0)

/-- At every positive radius the ambient test restricts to the prescribed
separated variation of the cylinder. -/
theorem constantCylinderAmbientTest_apply_on_cylinder (a : Vec d) (φ : Point n → ℝ)
    (W : Vec d → Vec d) {r : ℝ} (hr : 0 < r) {θ : Vec d} (hθ : ‖θ‖ = 1) (y : Vec n) :
    constantCylinderAmbientTest a φ W (a + r • θ, y) = (φ (r,y) • W θ, 0) := by
  simp only [constantCylinderAmbientTest, add_sub_cancel_left, norm_smul, hθ, mul_one,
    Real.norm_of_nonneg hr.le, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- A positive-radius base support makes the pullback identically zero
near each spine point. Smoothness of the norm and normalized transverse
position away from that spine gives smoothness of the ambient test. -/
theorem contDiff_constantCylinderAmbientTest (a : Vec d) {φ : Point n → ℝ} {W : Vec d → Vec d}
    {m : ℕ∞ω} (hφ : ContDiff ℝ m φ) (hW : ContDiff ℝ m W)
    (hs : tsupport φ ⊆ Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) :
    ContDiff ℝ m (constantCylinderAmbientTest a φ W) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z.1 = a
  · let base (p : Vec d × Vec n) : Point n := (‖p.1 - a‖, p.2)
    have hbase : Continuous base := (continuous_fst.sub continuous_const).norm.prodMk continuous_snd
    have hoff : base z ∉ tsupport φ := by
      intro hzφ
      have h := (hs hzφ).1
      change 0 < ‖z.1 - a‖ at h
      exact (lt_irrefl (0 : ℝ)) (by simpa only [hz, sub_self, norm_zero] using h)
    refine (contDiffAt_const (c := (0 : Vec d × Vec n))).congr_of_eventuallyEq ?_
    filter_upwards [hbase.continuousAt.eventually ((isClosed_tsupport φ).isOpen_compl.mem_nhds hoff)]
      with p hp
    have hzφ := image_eq_zero_of_notMem_tsupport hp
    change (φ (base p) • W (‖p.1 - a‖⁻¹ • (p.1 - a)), (0 : Vec n)) = 0
    rw [hzφ, zero_smul]
    rfl
  · have hpos : ContDiffAt ℝ m (fun p : Vec d × Vec n => p.1 - a) z :=
      contDiffAt_fst.sub contDiffAt_const
    have hne : z.1 - a ≠ 0 := sub_ne_zero.mpr hz
    have hrad := hpos.norm ℝ hne
    have hbase := hrad.prodMk (contDiffAt_snd (𝕜 := ℝ) (n := m) (p := z))
    have hangle := (hrad.inv (norm_ne_zero_iff.mpr hne)).smul hpos
    exact ((hφ.contDiffAt.comp z hbase).smul (hW.contDiffAt.comp z hangle)).prodMk contDiffAt_const

/-- The norm determines the transverse distance from the translation, so
the pullback of a compact base support is contained in bounded transverse and
spine balls. The angular test need not be compactly supported. -/
theorem hasCompactSupport_constantCylinderAmbientTest (a : Vec d) {φ : Point n → ℝ}
    (hφ : HasCompactSupport φ) (W : Vec d → Vec d) :
    HasCompactSupport (constantCylinderAmbientTest a φ W) := by
  obtain ⟨R, hR⟩ := hφ.isBounded.subset_closedBall (0 : Point n)
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall a R).prod (isCompact_closedBall (0 : Vec n) R))
  intro p hp
  let base : Point n := (‖p.1 - a‖, p.2)
  have hbase : base ∈ tsupport φ := subset_tsupport φ (fun h => hp (by
    change (φ base • W (‖p.1 - a‖⁻¹ • (p.1 - a)), (0 : Vec n)) = 0
    rw [h, zero_smul]
    rfl))
  have hnorm := mem_closedBall_zero_iff.mp (hR hbase)
  have hrad : ‖p.1 - a‖ ≤ ‖base‖ :=
    (Real.norm_of_nonneg (norm_nonneg (p.1 - a))).symm.le.trans (norm_fst_le base)
  exact ⟨by simpa only [mem_closedBall, dist_eq_norm] using hrad.trans hnorm,
    mem_closedBall_zero_iff.mpr ((norm_snd_le base).trans hnorm)⟩

end
end Schauder.Analyticity
