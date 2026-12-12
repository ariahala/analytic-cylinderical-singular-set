import Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationAnchorRemainder
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineAnchor
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionOperators
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderNorms

/-!
# Remainder bounds in terms of cylinder jet norms
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Subtract the tangential average of the signed quotient. -/
noncomputable def tangentialDiffQuotRemainder (ℓ : ℝ) (K : Vec n → ℝ)
    (t : ℝ) (v : Vec n) (u : Point n → E) : Point n → E :=
  tangentialDiffQuot t v u - tangentialConvolve ℓ K (tangentialDiffQuot t v u)

omit [CompleteSpace E] in
theorem tangentialDiffQuotRemainder_radial_smul (ℓ : ℝ) (K : Vec n → ℝ)
    (t : ℝ) (v : Vec n) (b : ℝ → ℝ) (u : Point n → E) (p : Point n) :
    tangentialDiffQuotRemainder ℓ K t v (fun q => b q.1 • u q) p =
      b p.1 • tangentialDiffQuotRemainder ℓ K t v u p := by
  have hD : tangentialDiffQuot t v (fun q => b q.1 • u q) =
      fun q => b q.1 • tangentialDiffQuot t v u q :=
    funext (tangentialDiffQuot_radial_smul t v b u)
  simp only [tangentialDiffQuotRemainder, Pi.sub_apply, hD,
    tangentialConvolve_radial_smul, smul_sub]

omit [CompleteSpace E] in
private theorem dirDeriv_axial_radial_pow_smul (j : Fin n) (a : ℕ)
    {u : Point n → E} {p : Point n} (hu : ContDiffAt ℝ 1 u p) :
    dirDeriv (tangentDir j) (fun q => q.1 ^ a • u q) p =
      p.1 ^ a • dirDeriv (tangentDir j) u p := by
  rcases p with ⟨r, y⟩
  let e := EuclideanSpace.single j (1 : ℝ)
  have hu' := hu.differentiableAt one_ne_zero
  have hw : DifferentiableAt ℝ (fun q : Point n => q.1 ^ a • u q) (r, y) :=
    ((contDiff_fst.pow a).contDiffAt.smul hu).differentiableAt one_ne_zero
  change dirDeriv (0, e) (fun q => q.1 ^ a • u q) (r, y) =
    r ^ a • dirDeriv (0, e) u (r, y)
  rw [← fderiv_spine_slice_apply hw, ← fderiv_spine_slice_apply hu']
  have hslice : DifferentiableAt ℝ (fun x : Vec n => u (r, x)) y :=
    hu'.comp y (by fun_prop)
  change fderiv ℝ (r ^ a • (fun x : Vec n => u (r, x))) y e = _
  rw [fderiv_const_smul hslice, smul_apply]

omit [CompleteSpace E] in
private theorem norm_sub_axial_of_weighted_gradient (j : Fin n) (a : ℕ)
    {u : Point n → E} {p q : Point n}
    (hp : ContDiffAt ℝ 1 u p) (hq : ContDiffAt ℝ 1 u q) :
    let w := fun x : Point n => x.1 ^ a • u x
    ‖dirDeriv (tangentDir j) w p - dirDeriv (tangentDir j) w q‖ ≤
      ‖p.1 ^ a • cylGradient u p - q.1 ^ a • cylGradient u q‖ := by
  intro w
  rw [dirDeriv_axial_radial_pow_smul j a hp, dirDeriv_axial_radial_pow_smul j a hq]
  exact PiLp.norm_apply_le (p.1 ^ a • cylGradient u p - q.1 ^ a • cylGradient u q) j.succ

/-- The near-spine anchor uses the weighted first derivatives and only one
finite difference. It requires no control of the constant translation mode. -/
theorem norm_weighted_tangentialDiffQuotRemainder_le
    (α B : ℝ≥0) (j : Fin n) (a : ℕ) {t : ℝ} (ht : t ≠ 0)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (K : Vec n → ℝ) (hK : Continuous K)
    (hNonneg : ∀ b ∈ Metric.closedBall 0 ℓ, 0 ≤ K b)
    (hMass : (∫ b in Metric.closedBall 0 ℓ, K b) = 1)
    {R S T : ℝ} (hFitK : ℓ + R ≤ S) (hFitT : |t| + S ≤ T)
    {u : Point n → E} (hu : ContDiffOn ℝ 1 u (cylinder n T))
    (hG : ∀ p ∈ cylinder n T, ∀ q ∈ cylinder n T,
      ‖p.1 ^ a • cylGradient u p - q.1 ^ a • cylGradient u q‖ ≤
        (B : ℝ) * jointDist p q ^ (α : ℝ)) :
    ∀ p ∈ cylinder n R,
      ‖p.1 ^ a • tangentialDiffQuotRemainder ℓ K t (EuclideanSpace.single j 1) u p‖ ≤
        (B : ℝ) * ℓ ^ (α : ℝ) := by
  let v : Vec n := EuclideanSpace.single j 1
  let w (p : Point n) := p.1 ^ a • u p
  have hv : ‖v‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one j
  have hstep : ‖t • v‖ + S ≤ T := by
    rwa [norm_smul, hv, mul_one, Real.norm_eq_abs]
  have hopen : IsOpen (cylinder n T) := isOpen_Ioo.prod Metric.isOpen_ball
  have hw : ContDiffOn ℝ 1 w (cylinder n T) := (contDiff_fst.pow a).contDiffOn.smul hu
  have hW (p : Point n) (hp : p ∈ cylinder n T) (q : Point n) (hq : q ∈ cylinder n T) :
      ‖dirDeriv (0, v) w p - dirDeriv (0, v) w q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ) :=
    (norm_sub_axial_of_weighted_gradient j a
      (hu.contDiffAt (hopen.mem_nhds hp)) (hu.contDiffAt (hopen.mem_nhds hq))).trans (hG p hp q hq)
  intro p hp
  have h := norm_tangentialDiffQuot_remainder_le_dirDeriv α B ht v hℓ K hK
    hNonneg hMass hFitK hstep hw hW p hp
  change ‖tangentialDiffQuotRemainder ℓ K t v w p‖ ≤ _ at h
  rwa [tangentialDiffQuotRemainder_radial_smul ℓ K t v (fun r => r ^ a) u p] at h

/-- The even-kernel gain with an additional radial factor on the Hessian.
The same estimate applies to a height, a translation, and a degree-one coefficient. -/
theorem norm_tangentialDiffQuotRemainder_le_radial_hessian
    (α B : ℝ≥0) (j : Fin n) (a : ℕ) {t : ℝ} (ht : t ≠ 0)
    {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (K : Vec n → ℝ) (hK : Continuous K) (hEven : ∀ b, K (-b) = K b)
    (hNonneg : ∀ b ∈ Metric.closedBall 0 ℓ, 0 ≤ K b)
    (hMass : (∫ b in Metric.closedBall 0 ℓ, K b) = 1)
    {R S : ℝ} (hFit : ℓ + |t| + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    (hH : ∀ p ∈ cylinder n S, ∀ q ∈ cylinder n S,
      ‖p.1 ^ a • weightedHessian u p - q.1 ^ a • weightedHessian u q‖ ≤
        (B : ℝ) * jointDist p q ^ (α : ℝ)) :
    ∀ p ∈ cylinder n R,
      ‖tangentialDiffQuotRemainder ℓ K t (EuclideanSpace.single j 1) u p‖ ≤
        ((n : ℝ) ^ 2 * (B : ℝ) / p.1 ^ (a + 1)) * ℓ ^ (1 + (α : ℝ)) := by
  rintro ⟨r, y⟩ hp
  let v : Vec n := EuclideanSpace.single j 1
  have hv : ‖v‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one j
  have htV : ‖t • v‖ = |t| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
  have hr : 0 < r := hp.1.1
  have hR : R ≤ S := by linarith only [hFit, hℓ, abs_nonneg t]
  have hy : ‖y‖ < R := by simpa only [Metric.mem_ball, dist_zero_right] using hp.2
  have hInside (x : Vec n) (hx : x ∈ Metric.closedBall y (ℓ + ‖t • v‖)) :
      (r, x) ∈ cylinder n S := by
    have hxy : ‖x - y‖ ≤ ℓ + |t| := by
      simpa only [Metric.mem_closedBall, dist_eq_norm, htV] using hx
    have hsum : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by simpa only [sub_add_cancel] using norm_add_le (x - y) y
    refine ⟨⟨hr, hp.1.2.trans_le hR⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    linarith only [hsum, hy, hxy, hFit]
  have hU (x : Vec n) (hx : x ∈ Metric.closedBall y (ℓ + ‖t • v‖)) :
      ContDiffAt ℝ 2 u (r, x) :=
    hu.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds (hInside x hx))
  have hPow : 0 < r ^ a := pow_pos hr _
  have hH' (x : Vec n) (hx : x ∈ Metric.closedBall y (ℓ + ‖t • v‖))
      (z : Vec n) (hz : z ∈ Metric.closedBall y (ℓ + ‖t • v‖)) :
      ‖weightedHessian u (r, x) - weightedHessian u (r, z)‖ ≤
        ((B : ℝ) / r ^ a) * ‖x - z‖ ^ (α : ℝ) := by
    have h := hH (r, x) (hInside x hx) (r, z) (hInside z hz)
    change ‖r ^ a • weightedHessian u (r, x) - r ^ a • weightedHessian u (r, z)‖ ≤ _ at h
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hPow.le] at h
    simp only [jointDist, sub_self, abs_zero, zero_add] at h
    calc
      _ ≤ ((B : ℝ) * ‖x - z‖ ^ (α : ℝ)) / r ^ a :=
        (le_div_iff₀ hPow).2 (by simpa only [mul_comm (r ^ a)] using h)
      _ = _ := by ring
  have he := norm_tangentialRemainder_le_weightedHessian hr y v ht hℓ α.coe_nonneg
    (div_nonneg B.coe_nonneg hPow.le) K hK hEven hNonneg hMass u hU hH'
  change ‖tangentialDiffQuotRemainder ℓ K t v u (r, y)‖ ≤ _
  calc
    _ ≤ _ := he
    _ = _ := by
      change (n : ℝ) ^ 2 * ((B : ℝ) / r ^ a / r) * ‖v‖ * ℓ ^ (1 + (α : ℝ)) =
        ((n : ℝ) ^ 2 * (B : ℝ) / r ^ (a + 1)) * ℓ ^ (1 + (α : ℝ))
      rw [hv, mul_one, div_div, pow_succ r a, mul_div_assoc]

/-- The forcing remainder on any input patch of scale at most the gap. -/
theorem cylScaledHolderOn_tangentialRemainder_le
    (α B : ℝ≥0) {ℓ ρ δ : ℝ} (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ)
    (hℓδ : ℓ ≤ δ) (hρδ : ρ ≤ δ)
    (K : Vec n → ℝ) (hK : Continuous K)
    (hNonneg : ∀ b ∈ Metric.closedBall 0 ℓ, 0 ≤ K b)
    (hMass : (∫ b in Metric.closedBall 0 ℓ, K b) = 1)
    {R S : ℝ} (hfit : ℓ + R ≤ S) {D : Set (Point n)} (hD : D ⊆ cylinder n R)
    {u : Point n → E} (hα : 0 < α) (hU : cylHolder α S u ≤ (B : ℝ≥0∞)) :
    cylScaledHolderOn α ρ D (u - tangentialConvolve ℓ K u) ≤
      ENNReal.ofReal (3 * (B : ℝ) * δ ^ (α : ℝ)) := by
  have hFin : cylHolder α S u < ⊤ := hU.trans_lt ENNReal.coe_lt_top
  have hB : (cylHolder α S u).toReal ≤ B := ENNReal.toReal_mono ENNReal.coe_ne_top hU
  have hH (p : Point n) (hp : p ∈ cylinder n S) (q : Point n) (hq : q ∈ cylinder n S) :
      ‖u p - u q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ) :=
    (norm_sub_le_cylHolder_mul_on hFin hp hq).trans
      (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))
  refine (cylScaledHolderOn_tangentialConvolve_remainder_le α B hℓ hρ
    K hK hNonneg hMass hfit hD (uniformContinuousOn_of_cylHolder hα hFin).continuousOn hH).trans ?_
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (B : ℝ) * (δ ^ (α : ℝ) + 2 * δ ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.rpow_le_rpow hℓ hℓδ α.coe_nonneg)
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ hρδ α.coe_nonneg) (by norm_num))) B.coe_nonneg
    _ = _ := by ring

end Schauder.Analyticity
