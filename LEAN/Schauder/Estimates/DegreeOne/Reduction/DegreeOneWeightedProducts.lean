import Schauder.Analysis.Holder.CoordinateArrayBounds
import Schauder.Analysis.Calculus.CoordinateProductHessian
import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

namespace Schauder

open Filter Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

local notation "G[" n "," d "]" => PiLp 2 (fun _ : Fin (n + 1) => Vec d)
local notation "H[" n "," d "]" => PiLp 2 (fun _ : Fin (n + 1) => G[n,d])

private def degreeOneRadialCoeff (n : ℕ) (i : Fin (n + 1)) : ℝ := (coordDir n i).1

private theorem norm_degreeOneRadialCoeff_le (n : ℕ) (i : Fin (n + 1)) :
    ‖degreeOneRadialCoeff n i‖ ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [degreeOneRadialCoeff, coordDir, radialDir]
  · simp [degreeOneRadialCoeff, coordDir, tangentDir]

/-- The gradient term produced by differentiating one radial factor. -/
def degreeOneGradientCorrection (n d : ℕ) : Vec d →L[ℝ] G[n,d] := by
  let L : Vec d →ₗ[ℝ] G[n,d] :=
    { toFun := fun z => WithLp.toLp 2 (fun i => degreeOneRadialCoeff n i • z)
      map_add' := fun x y => by ext i : 1; exact smul_add _ _ _
      map_smul' := fun c x => by ext i : 1; exact smul_comm _ _ _ }
  refine L.mkContinuous (n + 1) (fun z => ?_)
  apply (norm_piLp_two_le_sum _).trans
  calc
    _ ≤ ∑ _ : Fin (n + 1), ‖z‖ := by
      apply Finset.sum_le_sum
      intro i hi
      change ‖degreeOneRadialCoeff n i • z‖ ≤ ‖z‖
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_degreeOneRadialCoeff_le n i)
    _ = _ := by simp

/-- The cross terms produced by twice differentiating a radial factor times a function. -/
def degreeOneHessianCorrection (n d : ℕ) : G[n,d] →L[ℝ] H[n,d] := by
  let L : G[n,d] →ₗ[ℝ] H[n,d] :=
    { toFun := fun g => WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j =>
        degreeOneRadialCoeff n i • g j + degreeOneRadialCoeff n j • g i))
      map_add' := fun x y => by
        ext i j : 2
        change degreeOneRadialCoeff n i • (x j + y j) +
          degreeOneRadialCoeff n j • (x i + y i) = _
        simp only [smul_add, WithLp.ofLp_add, Pi.add_apply]
        abel
      map_smul' := fun c x => by
        ext i j : 2
        change degreeOneRadialCoeff n i • (c • x j) +
          degreeOneRadialCoeff n j • (c • x i) =
            c • (degreeOneRadialCoeff n i • x j + degreeOneRadialCoeff n j • x i)
        rw [smul_add, smul_comm (degreeOneRadialCoeff n i) c,
          smul_comm (degreeOneRadialCoeff n j) c] }
  refine L.mkContinuous (2 * (n + 1) * (n + 1)) (fun x => ?_)
  apply (norm_piLp_two_le_sum _).trans
  calc
    _ ≤ ∑ _ : Fin (n + 1), ∑ _ : Fin (n + 1), (2 * ‖x‖) := by
      apply Finset.sum_le_sum
      intro i hi
      apply (norm_piLp_two_le_sum _).trans
      apply Finset.sum_le_sum
      intro j hj
      change ‖degreeOneRadialCoeff n i • x j + degreeOneRadialCoeff n j • x i‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, two_mul]
      exact add_le_add
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_degreeOneRadialCoeff_le n i)).trans
          (PiLp.norm_apply_le x j))
        ((mul_le_of_le_one_left (norm_nonneg _) (norm_degreeOneRadialCoeff_le n j)).trans
          (PiLp.norm_apply_le x i))
    _ = _ := by simp; ring

theorem degree_one_gradient_correction_apply {n d : ℕ} (z : Vec d) (i : Fin (n + 1)) :
    degreeOneGradientCorrection n d z i = (coordDir n i).1 • z := rfl

theorem degree_one_hessian_correction_apply {n d : ℕ} (g : G[n,d]) (i j : Fin (n + 1)) :
    degreeOneHessianCorrection n d g i j =
      (coordDir n i).1 • g j + (coordDir n j).1 • g i := rfl

theorem norm_degreeOneGradientCorrection_le (n d : ℕ) :
    ‖degreeOneGradientCorrection n d‖ ≤ (n + 1 : ℝ) := by
  unfold degreeOneGradientCorrection
  apply LinearMap.mkContinuous_norm_le
  positivity

theorem norm_degreeOneHessianCorrection_le (n d : ℕ) :
    ‖degreeOneHessianCorrection n d‖ ≤ 2 * (n + 1 : ℝ) * (n + 1) := by
  unfold degreeOneHessianCorrection
  apply LinearMap.mkContinuous_norm_le
  positivity

/-- The product rule identifies the first weighted derivative with the
height's gradient minus the radial correction. -/
theorem degree_one_weighted_gradient_eq {n d : ℕ} (z : Point n → Vec d) (p : Point n)
    (hz : DifferentiableAt ℝ z p) :
    p.1 • cylGradient z p =
      cylGradient (fun q => q.1 • z q) p - degreeOneGradientCorrection n d (z p) := by
  let l : Point n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  have hp : fderiv ℝ (fun q : Point n => l q • z q) p =
      l p • fderiv ℝ z p + l.smulRight (z p) :=
    (l.hasFDerivAt.smul hz.hasFDerivAt).fderiv
  ext i : 1
  change p.1 • fderiv ℝ z p (coordDir n i) =
    fderiv ℝ (fun q => l q • z q) p (coordDir n i) -
      degreeOneGradientCorrection n d (z p) i
  rw [hp, degree_one_gradient_correction_apply]
  simp only [ContinuousLinearMap.add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  exact add_sub_cancel_right _ _ |>.symm

/-- Apply the same coordinate product rule to the Hessian with one
additional factor of the radius. -/
theorem degree_one_weighted_hessian_eq {n d : ℕ} (z : Point n → Vec d) (p : Point n)
    (hz : ContDiffAt ℝ 2 z p) :
    p.1 • weightedHessian z p =
      weightedHessian (fun q => q.1 • z q) p -
        degreeOneHessianCorrection n d (p.1 • cylGradient z p) := by
  let l : Point n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  let v : Point n → Vec d := fun q => l q • z q
  have hv : ContDiffAt ℝ 2 v p := l.contDiff.contDiffAt.smul hz
  ext i j : 2
  change p.1 • (p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) z) p) =
    p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) v) p -
      degreeOneHessianCorrection n d (p.1 • cylGradient z p) i j
  rw [degree_one_hessian_correction_apply, dirDeriv_dirDeriv_eq_secondFDeriv hz,
    dirDeriv_dirDeriv_eq_secondFDeriv hv]
  have hg (a : Fin (n + 1)) :
      (p.1 • cylGradient z p) a = p.1 • fderiv ℝ z p (coordDir n a) := rfl
  rw [hg, hg]
  have h : p.1 • fderiv ℝ (fderiv ℝ z) p (coordDir n i) (coordDir n j) =
      fderiv ℝ (fderiv ℝ v) p (coordDir n i) (coordDir n j) -
        (coordDir n i).1 • fderiv ℝ z p (coordDir n j) -
        (coordDir n j).1 • fderiv ℝ z p (coordDir n i) :=
    coordinateProduct_weighted_hessian l z p (coordDir n i) (coordDir n j) hz
  rw [h, smul_sub, smul_sub]
  rw [smul_comm p.1 (coordDir n i).1, smul_comm p.1 (coordDir n j).1, sub_sub]

private theorem degree_one_bounds_of_cylHolder {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {u : Point n → E} {α A : ℝ≥0} {R : ℝ}
    (hu : cylHolder α R u ≤ (A : ℝ≥0∞)) :
    (∀ p ∈ cylinder n R, ‖u p‖ ≤ (A : ℝ)) ∧
      (∀ p ∈ cylinder n R, ∀ q ∈ cylinder n R,
        ‖u p - u q‖ ≤ (A : ℝ) * jointDist p q ^ (α : ℝ)) := by
  have htop : (A : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
  have hfin := hu.trans_lt htop.lt_top
  have hsup : cylSup R u ≤ cylHolder α R u := le_add_of_nonneg_right zero_le
  have hs := hsup.trans hu
  have hr := ENNReal.toReal_mono htop hu
  refine ⟨fun p hp => (norm_le_toReal_cylSup (hs.trans_lt htop.lt_top) hp).trans ?_,
    fun p hp q hq => (norm_sub_le_cylHolder_mul_on hfin hp hq).trans ?_⟩
  · simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono htop hs
  · exact mul_le_mul_of_nonneg_right (by simpa only [ENNReal.coe_toReal] using hr)
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)

/-- Subtracting a linear correction combines the two Hölder bounds. -/
theorem degree_one_cylHolder_sub_correction {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u w : Point n → E} {v : Point n → F} (L : F →L[ℝ] E)
    {α A B C : ℝ≥0} {R : ℝ}
    (hL : ‖L‖ ≤ (C : ℝ)) (hu : cylHolder α R u ≤ (A : ℝ≥0∞))
    (hv : cylHolder α R v ≤ (B : ℝ≥0∞))
    (he : EqOn w (fun p => u p - L (v p)) (cylinder n R)) :
    cylHolder α R w ≤ (((A + C * B) + (A + C * B) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨huS, huI⟩ := degree_one_bounds_of_cylHolder hu
  obtain ⟨hvS, hvI⟩ := degree_one_bounds_of_cylHolder hv
  have hMul (x : F) : ‖L x‖ ≤ (C : ℝ) * ‖x‖ :=
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
  apply cylHolder_le_of_pointwise
  · intro p hp
    rw [he hp]
    exact (norm_sub_le _ _).trans
      (add_le_add (huS p hp) ((hMul _).trans (mul_le_mul_of_nonneg_left (hvS p hp) C.coe_nonneg)))
  · intro p hp q hq
    rw [he hp, he hq, show u p - L (v p) - (u q - L (v q)) =
      (u p - u q) - L (v p - v q) by rw [map_sub]; abel]
    apply (norm_sub_le _ _).trans
    have h := add_le_add (huI p hp q hq)
      ((hMul _).trans (mul_le_mul_of_nonneg_left (hvI p hp q hq) C.coe_nonneg))
    exact h.trans_eq (by push_cast; ring)

end

end Schauder
