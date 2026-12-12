import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCanonical
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialRadii
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrialNorm
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDifferenceEstimate

/-! # Lemma 2.11 for the actual signed differences of a stationary trial -/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxRecDepth 1800
set_option maxHeartbeats 1000000
variable {l d n k s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- One localization constant controls every canonical trial, coordinate,
signed step and pair of nested radii. -/
def ControlsTangentialDifferences (A : LinkAtlas l Γ) (k n s : ℕ) (α : ℝ≥0) (C : ℝ≥0) : Prop :=
  ∀ {b : ℝ} (T : SimonWeakTranslationTrial A k n s b), T.HasCanonicalAngular →
  ∀ (fH : Point n → LinkSobolev A s) (f₀ : Point n → Vec d) (f₁ : Point n → ↥(linkDegreeOneSubspace A k)),
  MinimalLinearSystemOn A k b T.height fH T.center f₀ T.label f₁ →
  cylMinimalYOn A k α 1 (cylinder n b) fH f₀ f₁ < ⊤ → T.mixedSeminorm α < ⊤ →
  ∀ {r R : ℝ}, 1/2 ≤ r → r < R → ∀ (hRb : R ≤ b), R ≤ 1 →
  ∀ (j : Fin n) (t : ℝ), 0 < |t| → |t| < (R-r)/8 →
  let e : Vec n := EuclideanSpace.single j 1
  T.differenceNorm α t e r ≤ (C : ℝ≥0∞) *
    (cylMinimalYOn A k α 1 (cylinder n (R-(R-r)/4))
      (tangentialDiffQuot t e fH) (tangentialDiffQuot t e f₀) (tangentialDiffQuot t e f₁) +
      ENNReal.ofReal ((R-r)⁻¹) * (T.restrictTrial hRb).mixedSeminorm α)

theorem exists_controlsTangentialDifferences (l m n s : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : (l : ℝ)/2+2 < (s : ℝ)) (Γ : Set (Vec (l+1+m))) (σ : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (α : ℝ≥0) (hα : 0 < α) :
    ∃ C : ℝ≥0, ∀ A : LinkAtlas l Γ, is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A (l+1) αsp → (α : ℝ) < min σ αsp →
        ControlsTangentialDifferences A (l+1) n s α C := by
  obtain ⟨C,hC⟩ := proposition_2_11_difference_quotient l m n s hl hm hn hs Γ σ hσ₀ hσ₁ α hα
  refine ⟨C,?_⟩
  intro A hA αsp hsp hαsp b T hc fH f₀ f₁ sys hY hX r R hr hrR hRb hR j t ht hstep e
  have hs₂ : 2 ≤ s := by
    by_contra! h
    have h' : (s : ℝ) ≤ 1 := by exact_mod_cast (show s ≤ 1 by omega)
    linarith only [hs,h',Nat.cast_nonneg (α := ℝ) l]
  have sphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hA.1.2.1 θ.property)
  have hfit : ‖t • e‖ + r ≤ b := by
    rw [norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one j, mul_one, Real.norm_eq_abs]
    linarith only [hrR,hstep,hRb]
  let W := T.restrictTrial hRb
  obtain ⟨U,M,H,hBlocks,est⟩ := hC A hA αsp hsp hαsp hr hrR hR j t ht hstep
    W.height fH W.center f₀ W.label f₁ W.angularGradient W.mixedHessian W.angularHessian
    (sys.mono_radius hRb) (W.blocks hs₂)
    ((cylMinimalYOn_mono_radius A (l+1) α hRb fH f₀ f₁).trans_lt hY)
    ((T.mixedSeminorm_restrictTrial_le hRb α).trans_lt hX)
  exact ((hc.diffQuotTrial sphere t e hfit).mixedSeminorm_le_of_blocks hs₂ α U M H hBlocks).trans est

end
end Schauder.Analyticity
