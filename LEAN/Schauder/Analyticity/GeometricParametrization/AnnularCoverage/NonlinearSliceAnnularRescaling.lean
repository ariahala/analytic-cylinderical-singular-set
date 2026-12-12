import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJets

/-! # Annular rescaling of the nonlinear slice data

The normalization at a spine point acts on the height, transverse center and
link label with their respective amplitudes. The formulas apply to fields
valued in the angular Sobolev spaces as well as the finite-dimensional
translation and label spaces.
-/

namespace Schauder.Analyticity

open Set Metric ContinuousLinearMap
open scoped ContDiff ENNReal BigOperators

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The residual height on an annulus centered at the spine and dilated
by the reciprocal radius. Angular variables are carried in the target. -/
def annularRescaledHeight (y₀ : Vec n) (ρ : ℝ) (h : Point n → E) : Point n → E :=
  fun p => ρ⁻¹ • h (spineRescale y₀ ρ p)

/-- The translated and dilated transverse center, with the center of the
original annulus subtracted before dividing by the radius. -/
def annularRescaledCenter (y₀ : Vec n) (ρ : ℝ) (a₀ : E) (a : Point n → E) : Point n → E :=
  fun p => ρ⁻¹ • (a (spineRescale y₀ ρ p) - a₀)

/-- The link label pulls back along the rescaled base without an amplitude factor. -/
def annularRescaledLabel (y₀ : Vec n) (ρ : ℝ) (b : Point n → E) : Point n → E :=
  b ∘ spineRescale y₀ ρ

/-- Dividing by the current radial coordinate commutes with rescaling the height. -/
theorem annularRescaledHeight_div_radius (y₀ : Vec n) (ρ : ℝ) (h : Point n → E) :
    (fun p => p.1⁻¹ • annularRescaledHeight y₀ ρ h p) =
      (fun p => p.1⁻¹ • h p) ∘ spineRescale y₀ ρ := by
  funext p
  change p.1⁻¹ • (ρ⁻¹ • h (spineRescale y₀ ρ p)) =
    (ρ * p.1)⁻¹ • h (spineRescale y₀ ρ p)
  rw [smul_smul, mul_inv_rev]

private theorem contDiff_spineRescale (y₀ : Vec n) (ρ : ℝ) (m : ℕ∞ω) :
    ContDiff ℝ m (spineRescale y₀ ρ) := by
  change ContDiff ℝ m (fun p : Point n => (ρ • p.1, y₀ + ρ • p.2))
  exact (contDiff_fst.const_smul ρ).prodMk (contDiff_const.add (contDiff_snd.const_smul ρ))

/-- Each base derivative of a centered, dilated pullback contributes one
factor of the annulus radius. Smoothness is needed only at the image point. -/
theorem iteratedFDeriv_spineRescale (y₀ : Vec n) (ρ : ℝ) {u : Point n → E}
    {j : ℕ} {p : Point n} (hu : ContDiffAt ℝ j u (spineRescale y₀ ρ p)) :
    iteratedFDeriv ℝ j (u ∘ spineRescale y₀ ρ) p =
      ρ ^ j • iteratedFDeriv ℝ j u (spineRescale y₀ ρ p) := by
  let : ContinuousSMul ℝ (Point n) := Prod.continuousSMul
  let L : Point n →L[ℝ] Point n := ρ • ContinuousLinearMap.id ℝ (Point n)
  let a : Point n := (0, y₀)
  let v (q : Point n) := u (a + q)
  have hscale (q : Point n) : a + L q = spineRescale y₀ ρ q := by
    apply Prod.ext
    · change 0 + ρ * q.1 = ρ * q.1
      rw [zero_add]
    · rfl
  have hv : ContDiffAt ℝ j v (L p) := by
    rw [← hscale] at hu
    exact hu.comp (L p) (contDiffAt_const.add contDiffAt_id)
  obtain ⟨U, hU, hp, hvU⟩ := hv.contDiffOn' le_rfl (by simp)
  have hvU' : ContDiffOn ℝ j v U := by
    simpa only [insert_eq_of_mem (mem_univ (L p)), univ_inter] using hvU
  have hpre := hU.preimage L.continuous
  have hJ := L.iteratedFDerivWithin_comp_right hvU' hU.uniqueDiffOn hpre.uniqueDiffOn
    (i := j) (x := p) hp le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hpre hp, iteratedFDerivWithin_of_isOpen _ hU hp] at hJ
  have heq : u ∘ spineRescale y₀ ρ = v ∘ L := funext fun q => congrArg u (hscale q).symm
  rw [heq, hJ, ← hscale p, ← iteratedFDeriv_comp_add_left (f := u) j a (L p)]
  ext w
  change iteratedFDeriv ℝ j v (L p) (fun i => ρ • w i) =
    ρ ^ j • iteratedFDeriv ℝ j v (L p) w
  simpa only [RingHom.id_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ContinuousMultilinearMap.coe_coe] using
    (iteratedFDeriv ℝ j v (L p)).toMultilinearMap.map_smul_univ (fun _ => ρ) w

/-- Radius-weighted base derivatives commute with the centered dilation. -/
theorem weighted_iteratedFDeriv_spineRescale (y₀ : Vec n) (ρ : ℝ) {u : Point n → E}
    {j : ℕ} {p : Point n} (hu : ContDiffAt ℝ j u (spineRescale y₀ ρ p)) :
    p.1 ^ j • iteratedFDeriv ℝ j (u ∘ spineRescale y₀ ρ) p =
      (spineRescale y₀ ρ p).1 ^ j • iteratedFDeriv ℝ j u (spineRescale y₀ ρ p) := by
  rw [iteratedFDeriv_spineRescale y₀ ρ hu, smul_smul]
  change (p.1 ^ j * ρ ^ j) • iteratedFDeriv ℝ j u (spineRescale y₀ ρ p) =
    (ρ * p.1) ^ j • iteratedFDeriv ℝ j u (spineRescale y₀ ρ p)
  rw [mul_pow, mul_comm (p.1 ^ j)]

/-- The weighted derivatives of the normalized height agree with the original
ones at the physical point. In particular this includes the angular-valued
orders zero, one and two used in the initial mixed estimate. -/
theorem annularRescaledHeight_weighted_iteratedFDeriv (y₀ : Vec n) (ρ : ℝ)
    {h : Point n → E} {j : ℕ} {p : Point n}
    (hq : ContDiffAt ℝ j (fun q => q.1⁻¹ • h q) (spineRescale y₀ ρ p)) :
    p.1 ^ j • iteratedFDeriv ℝ j (fun q => q.1⁻¹ • annularRescaledHeight y₀ ρ h q) p =
      (spineRescale y₀ ρ p).1 ^ j •
        iteratedFDeriv ℝ j (fun q => q.1⁻¹ • h q) (spineRescale y₀ ρ p) := by
  rw [annularRescaledHeight_div_radius]
  exact weighted_iteratedFDeriv_spineRescale y₀ ρ hq

/-- A positive-order derivative of the rescaled center has one fewer radial
weight than its derivative order. The center subtraction contributes no
positive-order derivatives. -/
theorem annularRescaledCenter_weighted_iteratedFDeriv_succ (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) (a₀ : E) {a : Point n → E} {j : ℕ} {p : Point n}
    (ha : ContDiffAt ℝ (j + 1 : ℕ) a (spineRescale y₀ ρ p)) :
    p.1 ^ j • iteratedFDeriv ℝ (j + 1) (annularRescaledCenter y₀ ρ a₀ a) p =
      (spineRescale y₀ ρ p).1 ^ j • iteratedFDeriv ℝ (j + 1) a (spineRescale y₀ ρ p) := by
  let : ContinuousSMul ℝ (Point n) := Prod.continuousSMul
  let T := spineRescale y₀ ρ
  let c : Point n → E := fun _ => a₀
  let v := a - c
  have hc : ContDiffAt ℝ (j + 1 : ℕ) c (T p) := contDiffAt_const
  have hv : ContDiffAt ℝ (j + 1 : ℕ) v (T p) := ha.sub hc
  have hvT : ContDiffAt ℝ (j + 1 : ℕ) (v ∘ T) p :=
    hv.comp p (contDiff_spineRescale y₀ ρ _).contDiffAt
  have hJ : iteratedFDeriv ℝ (j + 1) v (T p) = iteratedFDeriv ℝ (j + 1) a (T p) := by
    dsimp only [v]
    rw [iteratedFDeriv_sub_apply ha hc]
    dsimp only [c]
    rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) a₀, Pi.zero_apply, sub_zero]
  change p.1 ^ j • iteratedFDeriv ℝ (j + 1) (fun q => ρ⁻¹ • (v ∘ T) q) p = _
  rw [iteratedFDeriv_const_smul_apply' hvT, iteratedFDeriv_spineRescale y₀ ρ hv, hJ]
  simp only [smul_smul]
  have hpow : ρ⁻¹ * ρ ^ (j + 1) = ρ ^ j := by
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hρ, one_mul]
  change (p.1 ^ j * (ρ⁻¹ * ρ ^ (j + 1))) • iteratedFDeriv ℝ (j + 1) a (T p) =
    (ρ * p.1) ^ j • iteratedFDeriv ℝ (j + 1) a (T p)
  rw [hpow, mul_pow, mul_comm (p.1 ^ j)]

/-- Each weighted derivative of the link label pulls back without an amplitude
factor. -/
theorem annularRescaledLabel_weighted_iteratedFDeriv (y₀ : Vec n) (ρ : ℝ)
    {b : Point n → E} {j : ℕ} {p : Point n}
    (hb : ContDiffAt ℝ j b (spineRescale y₀ ρ p)) :
    p.1 ^ j • iteratedFDeriv ℝ j (annularRescaledLabel y₀ ρ b) p =
      (spineRescale y₀ ρ p).1 ^ j • iteratedFDeriv ℝ j b (spineRescale y₀ ρ p) :=
  weighted_iteratedFDeriv_spineRescale y₀ ρ hb

/-- The weighted cylindrical arrays used in the angular norms of the initial
mixed bound are the pullbacks of their physical values. -/
theorem annularRescaledHeight_weightedArrays (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0)
    {h : Point n → E} {p : Point n}
    (hq : ContDiffAt ℝ 2 (fun q => q.1⁻¹ • h q) (spineRescale y₀ ρ p)) :
    let q := fun x => x.1⁻¹ • h x
    let qHat := fun x => x.1⁻¹ • annularRescaledHeight y₀ ρ h x
    qHat p = q (spineRescale y₀ ρ p) ∧
      rCylGradient qHat p = rCylGradient q (spineRescale y₀ ρ p) ∧
      rSqCylHessian qHat p = rSqCylHessian q (spineRescale y₀ ρ p) := by
  dsimp only
  refine ⟨congrFun (annularRescaledHeight_div_radius y₀ ρ h) p, ?_⟩
  rw [annularRescaledHeight_div_radius]
  exact ⟨rCylGradient_spineRescale y₀ hρ (hq.differentiableAt (by norm_num)),
    rSqCylHessian_spineRescale y₀ hρ hq⟩

/-- The corresponding center arrays are unchanged by rescaling. -/
theorem annularRescaledCenter_weightedArrays (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (a₀ : E)
    {a : Point n → E} {p : Point n} (ha : ContDiffAt ℝ 2 a (spineRescale y₀ ρ p)) :
    cylGradient (annularRescaledCenter y₀ ρ a₀ a) p = cylGradient a (spineRescale y₀ ρ p) ∧
      weightedHessian (annularRescaledCenter y₀ ρ a₀ a) p =
        weightedHessian a (spineRescale y₀ ρ p) := by
  let v (q : Point n) := a q - a₀
  have hv : ContDiffAt ℝ 2 v (spineRescale y₀ ρ p) := ha.sub contDiffAt_const
  have hD (w : Point n) : dirDeriv w v = dirDeriv w a := by
    funext q
    change fderiv ℝ (fun x => a x - a₀) q w = fderiv ℝ a q w
    rw [fderiv_sub_const]
  constructor
  · change cylGradient (fun q => ρ⁻¹ • v (spineRescale y₀ ρ q)) p = _
    rw [cylGradient_spineRescale y₀ hρ (hv.differentiableAt (by norm_num))]
    apply PiLp.ext
    intro i
    exact congrFun (hD (coordDir n i)) _
  · change weightedHessian (fun q => ρ⁻¹ • v (spineRescale y₀ ρ q)) p = _
    rw [weightedHessian_spineRescale y₀ hρ hv]
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    change (spineRescale y₀ ρ p).1 •
        dirDeriv (coordDir n i) (dirDeriv (coordDir n j) v) (spineRescale y₀ ρ p) =
      (spineRescale y₀ ρ p).1 •
        dirDeriv (coordDir n i) (dirDeriv (coordDir n j) a) (spineRescale y₀ ρ p)
    rw [hD]

/-- The metric balls used for local base estimates dilate by the same radius
as the joint distance used in the Hölder seminorm. -/
theorem dist_spineRescale (y₀ : Vec n) {ρ : ℝ} (hρ : 0 ≤ ρ) (p q : Point n) :
    dist (spineRescale y₀ ρ p) (spineRescale y₀ ρ q) = ρ * dist p q := by
  have h :
      spineRescale y₀ ρ p - spineRescale y₀ ρ q = ρ • (p - q) := by
    apply Prod.ext
    · change ρ * p.1 - ρ * q.1 = ρ * (p.1 - q.1)
      rw [mul_sub]
    · change y₀ + ρ • p.2 - (y₀ + ρ • q.2) = ρ • (p.2 - q.2)
      rw [add_sub_add_left_eq_sub, smul_sub]
  rw [dist_eq_norm, dist_eq_norm, h, norm_smul, Real.norm_of_nonneg hρ]

/-- A unit base ball maps onto the physical ball of radius `ρ * c` centered
at the physical image of its center. -/
theorem image_spineRescale_ball (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ)
    (p₀ : Point n) (c : ℝ) :
    spineRescale y₀ ρ '' ball p₀ c = ball (spineRescale y₀ ρ p₀) (ρ * c) := by
  have hmem (p : Point n) :
      spineRescale y₀ ρ p ∈ ball (spineRescale y₀ ρ p₀) (ρ * c) ↔ p ∈ ball p₀ c := by
    simp only [mem_ball, dist_spineRescale y₀ hρ.le, mul_lt_mul_iff_right₀ hρ]
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (hmem p).mpr hp
  · intro hq
    let p : Point n := (ρ⁻¹ * q.1, ρ⁻¹ • (q.2 - y₀))
    have heq : spineRescale y₀ ρ p = q := by
      apply Prod.ext
      · change ρ * (ρ⁻¹ * q.1) = q.1
        rw [← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
      · change y₀ + ρ • (ρ⁻¹ • (q.2 - y₀)) = q.2
        rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_comm y₀, sub_add_cancel]
    exact ⟨p, (hmem p).mp (heq.symm ▸ hq), heq⟩

omit [NormedSpace ℝ E] in
/-- The two-point Hölder quotient acquires the factor `ρ ^ α` under the
centered base dilation, for the manuscript's joint distance. -/
theorem jointHolderQuotient_spineRescale (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Point n → E) (α : ℝ) (p q : Point n) :
    ‖u (spineRescale y₀ ρ p) - u (spineRescale y₀ ρ q)‖ / jointDist p q ^ α =
      ρ ^ α * (‖u (spineRescale y₀ ρ p) - u (spineRescale y₀ ρ q)‖ /
        jointDist (spineRescale y₀ ρ p) (spineRescale y₀ ρ q) ^ α) := by
  have hd : 0 ≤ jointDist p q := add_nonneg (abs_nonneg _) (norm_nonneg _)
  rw [jointDist_spineRescale y₀ hρ.le p q, Real.mul_rpow hρ.le hd, ← mul_div_assoc,
    mul_div_mul_left _ _ (Real.rpow_pos_of_pos hρ α).ne']

omit [NormedSpace ℝ E] in
/-- Supremum norms are equal on a base set and its image under the centered
dilation. -/
theorem annularSup_spineRescale (y₀ : Vec n) (ρ : ℝ) (u : Point n → E) (S : Set (Point n)) :
    (⨆ p ∈ S, ENNReal.ofReal ‖u (spineRescale y₀ ρ p)‖) =
      ⨆ p ∈ spineRescale y₀ ρ '' S, ENNReal.ofReal ‖u p‖ :=
  (iSup_image (f := spineRescale y₀ ρ) (g := fun p => ENNReal.ofReal ‖u p‖) (t := S)).symm

omit [NormedSpace ℝ E] in
/-- The joint Hölder seminorm on the rescaled base is the physical seminorm
multiplied by the annular weight. The diagonal terms in the supremum are zero. -/
theorem annularHolderSeminorm_spineRescale (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ)
    (u : Point n → E) (α : ℝ) (S : Set (Point n)) :
    (⨆ p ∈ S, ⨆ q ∈ S, ENNReal.ofReal
      (‖u (spineRescale y₀ ρ p) - u (spineRescale y₀ ρ q)‖ / jointDist p q ^ α)) =
      ENNReal.ofReal (ρ ^ α) * ⨆ p ∈ spineRescale y₀ ρ '' S, ⨆ q ∈ spineRescale y₀ ρ '' S,
        ENNReal.ofReal (‖u p - u q‖ / jointDist p q ^ α) := by
  simp only [iSup_image, ENNReal.mul_iSup, jointHolderQuotient_spineRescale y₀ hρ u α,
    ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]

end

end Schauder.Analyticity
