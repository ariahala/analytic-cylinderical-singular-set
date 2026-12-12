import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedMixed
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear

/-! Exact conical witnesses for the averaged signed tangential quotient. -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff ENNReal NNReal

open private continuousOn_left_of_L2_pair continuousOn_right_of_L2_pair
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedMixed

variable {l d n s : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 1000000 in
/-- The averaged quotient uses the exact averaged quotients of the original
three angular witnesses. Their continuity follows from the mixed norm. -/
theorem has_cone_angular_blocks_tangentialConvolve_diffQuot
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (k : ℕ) (α : ℝ≥0) (hα : 0 < α) (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K)
    (t : ℝ) (v : Vec n) {R S : ℝ} (hfit : ℓ + ‖t • v‖ + R ≤ S)
    {zH : Point n → LinkSobolev A s} {z0 : Point n → Vec d}
    {z1 : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s}
    (hz : ContDiffOn ℝ 1 zH (cylinder n S))
    (hX : cylMinimalXOn A k α 1 (cylinder n S) zH z0 z1 U M H < ⊤)
    (hBlocks : ∀ p ∈ cylinder n S,
      has_cone_angular_blocks A hs zH (fun x => x.1⁻¹ • zH x) p (U p) (M p) (H p)) :
    ∀ p ∈ cylinder n R, has_cone_angular_blocks A hs
      (tangentialConvolve ℓ K (tangentialDiffQuot t v zH))
      (fun x => x.1⁻¹ • tangentialConvolve ℓ K (tangentialDiffQuot t v zH) x) p
      (tangentialConvolve ℓ K (tangentialDiffQuot t v U) p)
      (tangentialConvolve ℓ K (tangentialDiffQuot t v M) p)
      (tangentialConvolve ℓ K (tangentialDiffQuot t v H) p) := by
  let I := ℓ + R
  have hC : ℓ + R ≤ I := le_rfl
  have hD : ‖t • v‖ + I ≤ S := by dsimp [I]; linarith
  have hIS : I ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hD
  let q := fun p : Point n => p.1⁻¹ • zH p
  simp only [cylMinimalXOn, cylScaledHolderOn_one_cylinder] at hX
  obtain ⟨hX, _⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, _⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, _⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, _⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, _⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, hJ⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hq, hG⟩ := ENNReal.add_lt_top.mp hX
  have hU := continuousOn_right_of_L2_pair (uniformContinuousOn_of_cylHolder hα hG).continuousOn
  have hY := continuousOn_right_of_L2_pair (uniformContinuousOn_of_cylHolder hα hJ).continuousOn
  have hM := continuousOn_left_of_L2_pair hY
  have hH := continuousOn_right_of_L2_pair (continuousOn_right_of_L2_pair hY)
  have hQD {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point n → E}
      (hu : ContinuousOn u (cylinder n S)) :
      ContinuousOn (tangentialDiffQuot t v u) (cylinder n I) :=
    contDiffOn_zero.mp (contDiffOn_tangentialDiffQuot t v hD (contDiffOn_zero.mpr hu))
  have hBD : ∀ p ∈ cylinder n I, has_cone_angular_blocks A hs (tangentialDiffQuot t v zH)
      (tangentialDiffQuot t v q) p (tangentialDiffQuot t v U p)
      (tangentialDiffQuot t v M p) (tangentialDiffQuot t v H p) := by
    intro p hp
    have hpS : p ∈ cylinder n S :=
      (prod_mono (Ioo_subset_Ioo le_rfl hIS) (Metric.ball_subset_ball hIS)) hp
    have hshift := mapsTo_spineRescale_cylinder (t • v) zero_lt_one
      (show ‖t • v‖ + 1 * I ≤ S by simpa only [one_mul] using hD) hp
    have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
    exact has_cone_angular_blocks_tangentialDiffQuot A hsphere hs t v
      ((hz.contDiffAt (hOpen.mem_nhds hpS)).differentiableAt one_ne_zero)
      ((hz.contDiffAt (hOpen.mem_nhds hshift)).differentiableAt one_ne_zero)
      (hBlocks p hpS) (hBlocks _ hshift)
  have hQ : tangentialDiffQuot t v q = fun x => x.1⁻¹ • tangentialDiffQuot t v zH x := by
    funext x
    exact tangentialDiffQuot_radial_smul t v Inv.inv zH x
  have hQC : tangentialConvolve ℓ K (tangentialDiffQuot t v q) =
      fun x => x.1⁻¹ • tangentialConvolve ℓ K (tangentialDiffQuot t v zH) x := by
    rw [hQ]
    funext x
    exact tangentialConvolve_radial_smul ℓ K Inv.inv (tangentialDiffQuot t v zH) x
  rw [← hQC]
  exact has_cone_angular_blocks_tangentialConvolve A hsphere hs ℓ K hK hC
    (contDiffOn_tangentialDiffQuot t v hD hz)
    (hQD (uniformContinuousOn_of_cylHolder hα hq).continuousOn)
    (hQD hU) (hQD hM) (hQD hH) hBD

end Schauder.Analyticity
