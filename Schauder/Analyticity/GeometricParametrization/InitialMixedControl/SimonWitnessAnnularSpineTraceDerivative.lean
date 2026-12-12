import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonWitnessAnnularSpineTrace
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalResidualJets

/-! # Trace of the radial derivative of the physical center -/

namespace Schauder.Analyticity

open Filter Metric Set ContinuousLinearMap
open scoped ContDiff ENNReal Topology

variable {n d : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem fderiv_annularFrozenCenter_radial (c : Point n) (a₀ a : Vec d)
    (L : Vec n →L[ℝ] Vec d) :
    fderiv ℝ (annularFrozenCenter c a₀ L a) c ((1, 0) : Point n) = a := by
  let D : Point n →L[ℝ] Vec d :=
    L.comp (ContinuousLinearMap.snd ℝ ℝ (Vec n)) +
      (ContinuousLinearMap.fst ℝ ℝ (Vec n)).smulRight a
  have heq : annularFrozenCenter c a₀ L a = fun p => D p + (a₀ - L c.2) := by
    funext p
    change a₀ + L (p.2 - c.2) + p.1 • a = (L p.2 + p.1 • a) + (a₀ - L c.2)
    rw [map_sub]
    abel
  rw [heq, fderiv_add_const, D.fderiv]
  simp [D]

/-- At an annulus center the radial component of the first center jet differs
from the frozen coefficient by at most the physical residual norm. -/
theorem PhysicalAnnularGaugeBounds.radialCenterDerivative_sub_le
    {c : Point n} (hc : 0 < c.1) {G : Point n → Vec d × B} {a₀ a : Vec d}
    {L : Vec n →L[ℝ] Vec d} {b : B} {α M : ℝ} (hM : 0 ≤ M)
    (hG : DifferentiableAt ℝ (Prod.fst ∘ G) c)
    (h : PhysicalAnnularGaugeBounds c G a₀ L a b α M) :
    ‖fderiv ℝ (Prod.fst ∘ G) c ((1, 0) : Point n) - a‖ ≤ M := by
  let W : Point n → Vec d := Prod.fst ∘ G - annularFrozenCenter c a₀ L a
  let T := fun p => iteratedFDeriv ℝ 1 W p
  have hbound : physicalAnnularHolderNorm c.2 c.1 α T ≤ ENNReal.ofReal M := by
    have hb := h.1 0 (Nat.zero_le 1)
    simp only [pow_zero, one_smul] at hb
    change physicalAnnularHolderNorm c.2 c.1 α (fun p => iteratedFDeriv ℝ (0+1)
      (fun x => (G x).1 - annularFrozenCenter c a₀ L a x) p) ≤ ENNReal.ofReal M
    exact hb
  have hmem : c ∈ physicalAnnularBaseBall c := mem_ball_self (div_pos hc (by norm_num))
  have hsup : ENNReal.ofReal ‖T c‖ ≤ ⨆ p ∈ physicalAnnularBaseBall c, ENNReal.ofReal ‖T p‖ :=
    le_iSup_of_le c (le_iSup_of_le hmem le_rfl)
  have hAtT : ‖T c‖ ≤ M := (ENNReal.ofReal_le_ofReal_iff hM).mp
    ((hsup.trans (le_add_of_nonneg_right bot_le)).trans hbound)
  have hAt : ‖fderiv ℝ W c‖ ≤ M := by
    simpa only [T, norm_iteratedFDeriv_one] using hAtT
  have hF : DifferentiableAt ℝ (annularFrozenCenter c a₀ L a) c :=
    (contDiff_annularFrozenCenter c a₀ L a).contDiffAt.differentiableAt (by simp)
  have hD : fderiv ℝ W c ((1, 0) : Point n) = fderiv ℝ (Prod.fst ∘ G) c ((1, 0) : Point n) - a := by
    dsimp only [W]
    rw [fderiv_sub hG hF, sub_apply, fderiv_annularFrozenCenter_radial]
  rw [← hD]
  have hr : ‖((1, 0) : Point n)‖ = 1 := by simp [Prod.norm_def]
  simpa only [hr, mul_one] using ((fderiv ℝ W c).le_opNorm ((1, 0) : Point n)).trans
    (mul_le_mul_of_nonneg_right hAt (norm_nonneg _))

/-- For positive Simon exponent the radial derivative of the glued translation
tends to the frozen center coefficient at the fixed spine point. -/
theorem tendsto_radialCenterDerivative_of_annularGaugeBounds
    {G : Point n → Vec d × B} {y : Vec n} {a₀ a : Vec d} {L : Vec n →L[ℝ] Vec d}
    {b : B} {α rMax D σ : ℝ} (hD : 0 ≤ D) (hσ : 0 < σ)
    (hG : ∀ r ∈ Ioo 0 rMax, DifferentiableAt ℝ (Prod.fst ∘ G) (r, y))
    (h : ∀ r ∈ Ioo 0 rMax, PhysicalAnnularGaugeBounds (r, y) G a₀ L a b α (D * r ^ σ)) :
    Tendsto (fun r : ℝ => fderiv ℝ (Prod.fst ∘ G) (r, y) ((1, 0) : Point n))
      (𝓝[Ioo 0 rMax] 0) (𝓝 a) :=
  tendsto_radialDerivative_of_rpow_error hσ (fun r hr =>
    (h r hr).radialCenterDerivative_sub_le hr.1 (mul_nonneg hD (Real.rpow_nonneg hr.1.le _)) (hG r hr))

end Schauder.Analyticity
