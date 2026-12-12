import Schauder.Analyticity.Foundations.MixedWeightedSpaces.PhysicalCoordinateJetNorms
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationMixedFromNormalized

/-! # From physical base derivatives to the mixed conical norm

The coordinate maps keep the higher angular orders of the first two high-mode
jets. The conical blocks are then constructed from those lifts and the actual
derivatives of the divided height.
-/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

/-- The eight coordinate norms involve two order-zero, three order-one and
three order-two tensors. The cone-block reconstruction costs a factor of at
most `d + 5`. -/
def physicalMixedNormConstant (d n : ℕ) : ℕ :=
  (d + 5) * (2 + 3 * (n + 1) + 3 * (n + 1)^2)

set_option maxHeartbeats 800000 in
/-- A joint Hölder estimate for the physical multilinear jets of all three
fields gives the mixed norm, with angular block witnesses for the same high
field. -/
theorem exists_cylMinimalXOn_le_of_physical_operator_jets_with_hessian
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (k : ℕ) (α : ℝ≥0) (R : ℝ)
    (zH : Point n → LinkSobolev A s) (z0 : Point n → Vec d)
    (z1 : Point n → ↥(linkDegreeOneSubspace A k))
    (T0 : Point n → (Point n [×0]→L[ℝ] LinkSobolev A (s+2)))
    (T1 : Point n → (Point n [×1]→L[ℝ] LinkSobolev A (s+1)))
    (T2 : Point n → (Point n [×2]→L[ℝ] LinkSobolev A s))
    (hH : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R))
    (h0 : ContDiffOn ℝ 2 z0 (cylinder n R)) (h1 : ContDiffOn ℝ 2 z1 (cylinder n R))
    (hQ : ∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s+2 by omega)
      (physicalCoordinateJetZero n _ (T0 p)) (p.1⁻¹ • zH p))
    (hW : ∀ p ∈ cylinder n R, agrees_array_at_lower_order A (show s ≤ s+1 by omega)
      (physicalCoordinateJetOne n _ (T1 p)) (rCylGradient (fun x => x.1⁻¹ • zH x) p))
    (hT2 : ∀ p ∈ cylinder n R,
      T2 p = p.1 ^ 2 • iteratedFDeriv ℝ 2 (fun x => x.1⁻¹ • zH x) p)
    {B : ℝ≥0∞} (hB0 : cylHolder α R T0 ≤ B) (hB1 : cylHolder α R T1 ≤ B)
    (hB2 : cylHolder α R T2 ≤ B)
    (hBc : ∀ j ≤ 1, cylHolder α R (fun p : Point n =>
      p.1 ^ j • iteratedFDeriv ℝ (j+1) z0 p) ≤ B)
    (hBl : ∀ j ≤ 2, cylHolder α R (fun p : Point n =>
      p.1 ^ j • iteratedFDeriv ℝ j z1 p) ≤ B) :
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R,
        has_cone_angular_blocks A hs zH (fun x => x.1⁻¹ • zH x) p (U p) (M p) (H p)) ∧
      (∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s
          (physicalCoordinateJetZero n _ (T0 p)) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) zH p)) ∧
      cylMinimalXOn A k α 1 (cylinder n R) zH z0 z1 U M H ≤
        (physicalMixedNormConstant d n : ℝ≥0∞) * B := by
  let N : ℝ≥0∞ := (n + 1 : ℕ)
  have co0 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Point n → (Point n [×0]→L[ℝ] E)) (hF : cylHolder α R F ≤ B) :
      cylHolder α R (physicalCoordinateJetZero n E ∘ F) ≤ B :=
    (cylHolder_comp_contraction_le _ (norm_physicalCoordinateJetZero_le n E) α R F).trans hF
  have co1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Point n → (Point n [×1]→L[ℝ] E)) (hF : cylHolder α R F ≤ B) :
      cylHolder α R (physicalCoordinateJetOne n E ∘ F) ≤ N * B := by
    have h := cylHolder_comp_clm_le _ (B := (n+1 : ℕ))
      (by exact_mod_cast norm_physicalCoordinateJetOne_le n E) α R F
    exact h.trans (by simpa [N] using mul_le_mul_right hF N)
  have co2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : Point n → (Point n [×2]→L[ℝ] E)) (hF : cylHolder α R F ≤ B) :
      cylHolder α R (physicalCoordinateJetTwo n E ∘ F) ≤ N^2 * B := by
    have h := cylHolder_comp_clm_le _ (B := ((n+1 : ℕ) : ℝ≥0)^2)
      (by exact_mod_cast norm_physicalCoordinateJetTwo_le n E) α R F
    exact h.trans (by simpa [N] using mul_le_mul_right hF (N^2))
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have one {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (u : Point n → E) :
      (physicalCoordinateJetOne n E ∘ iteratedFDeriv ℝ 1 u) = cylGradient u :=
    funext (physicalCoordinateJetOne_iteratedFDeriv u)
  have sq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n R))
      (F : Point n → (Point n [×2]→L[ℝ] E))
      (he : ∀ p ∈ cylinder n R, F p = p.1^2 • iteratedFDeriv ℝ 2 u p) :
      cylHolder α R (rSqCylHessian u) = cylHolder α R (physicalCoordinateJetTwo n E ∘ F) := by
    apply cylHolder_congr
    intro p hp
    exact (congrArg (physicalCoordinateJetTwo n E) (he p hp) |>.trans
      (physicalCoordinateJetTwo_radial_sq_smul (hu.contDiffAt (hOpen.mem_nhds hp)))).symm
  have hh := (sq hH T2 hT2).trans_le (co2 T2 hB2)
  have hc0 := co1 _ (hBc 0 (by decide))
  simp only [pow_zero, one_smul, one] at hc0
  have hc1 := co2 _ (hBc 1 (by decide))
  have ec1 : EqOn (physicalCoordinateJetTwo n _ ∘
      (fun p : Point n => p.1^1 • iteratedFDeriv ℝ (1+1) z0 p))
      (weightedHessian z0) (cylinder n R) := by
    intro p hp
    simpa only [Function.comp_apply, pow_one] using
      physicalCoordinateJetTwo_radial_smul (h0.contDiffAt (hOpen.mem_nhds hp))
  rw [cylHolder_congr α R ec1] at hc1
  have hl0 := co0 _ (hBl 0 (by decide))
  simp only [Function.comp_def, pow_zero, one_smul, physicalCoordinateJetZero_iteratedFDeriv] at hl0
  have hl1 := co1 _ (hBl 1 (by decide))
  simp only [Function.comp_def, pow_one, physicalCoordinateJetOne_radial_smul] at hl1
  have hl2 := (sq h1 _ (fun _ _ => rfl)).trans_le (co2 _ (hBl 2 (by decide)))
  obtain ⟨U,M,H,hblocks,hExact,hX⟩ :=
    exists_cylMinimalXOn_le_of_normalized_jets_with_hessian A hsphere hs k α
    le_rfl zH z0 z1 _ _ hH hQ hW
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add (co0 T0 hB0) (co1 T1 hB1)) hh) hc0) hc1) hl0) hl1) hl2)
  refine ⟨U,M,H,hblocks,hExact,hX.trans_eq ?_⟩
  simp only [physicalMixedNormConstant,N,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,
    Nat.cast_one]
  ring

/-- The selected conical blocks and their mixed estimate. -/
theorem exists_cylMinimalXOn_le_of_physical_operator_jets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (k : ℕ) (α : ℝ≥0) (R : ℝ)
    (zH : Point n → LinkSobolev A s) (z0 : Point n → Vec d)
    (z1 : Point n → ↥(linkDegreeOneSubspace A k))
    (T0 : Point n → (Point n [×0]→L[ℝ] LinkSobolev A (s+2)))
    (T1 : Point n → (Point n [×1]→L[ℝ] LinkSobolev A (s+1)))
    (T2 : Point n → (Point n [×2]→L[ℝ] LinkSobolev A s))
    (hH : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R))
    (h0 : ContDiffOn ℝ 2 z0 (cylinder n R)) (h1 : ContDiffOn ℝ 2 z1 (cylinder n R))
    (hQ : ∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s+2 by omega)
      (physicalCoordinateJetZero n _ (T0 p)) (p.1⁻¹ • zH p))
    (hW : ∀ p ∈ cylinder n R, agrees_array_at_lower_order A (show s ≤ s+1 by omega)
      (physicalCoordinateJetOne n _ (T1 p)) (rCylGradient (fun x => x.1⁻¹ • zH x) p))
    (hT2 : ∀ p ∈ cylinder n R,
      T2 p = p.1 ^ 2 • iteratedFDeriv ℝ 2 (fun x => x.1⁻¹ • zH x) p)
    {B : ℝ≥0∞} (hB0 : cylHolder α R T0 ≤ B) (hB1 : cylHolder α R T1 ≤ B)
    (hB2 : cylHolder α R T2 ≤ B)
    (hBc : ∀ j ≤ 1, cylHolder α R (fun p : Point n =>
      p.1 ^ j • iteratedFDeriv ℝ (j+1) z0 p) ≤ B)
    (hBl : ∀ j ≤ 2, cylHolder α R (fun p : Point n =>
      p.1 ^ j • iteratedFDeriv ℝ j z1 p) ≤ B) :
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R,
        has_cone_angular_blocks A hs zH (fun x => x.1⁻¹ • zH x) p (U p) (M p) (H p)) ∧
      cylMinimalXOn A k α 1 (cylinder n R) zH z0 z1 U M H ≤
        (physicalMixedNormConstant d n : ℝ≥0∞) * B := by
  obtain ⟨U,M,H,hBlocks,_,hBounds⟩ :=
    exists_cylMinimalXOn_le_of_physical_operator_jets_with_hessian A hsphere hs k α R zH z0 z1 T0 T1 T2 hH h0 h1 hQ hW hT2 hB0 hB1 hB2 hBc hBl
  exact ⟨U,M,H,hBlocks,hBounds⟩


end Schauder.Analyticity
