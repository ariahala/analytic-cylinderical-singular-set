import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCanonical
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedRange
import Schauder.Analyticity.SpineLocalization.TangentialLocalizationEstimate

/-! # One inverse radius loss for the differentiated stationary system -/

namespace Schauder.Analyticity
open Set MeasureTheory
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 1800
set_option maxHeartbeats 1600000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Three-component physical source norm. -/
def stationarySourceNorm (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ)
    (f : Point n → SimonMixedSourceRange A k s) : ℝ≥0∞ :=
  cylMinimalYOn A k α 1 (cylinder n R) (fun p => (f p).1.val) (fun p => (f p).2.1) (fun p => (f p).2.2)

/-- Derivative form of Lemma 2.11, with the canonical representatives of a
given derivative trial and the differentiated three-component forcing. -/
def ControlsTangentialDerivative (A : LinkAtlas l Γ) (k n s : ℕ) (α : ℝ≥0) (C : ℝ≥0) : Prop :=
  ∀ {r R : ℝ}, 1/2 ≤ r → r < R → R ≤ 1 →
  ∀ (T : SimonWeakTranslationTrial A k n s R) (D : SimonWeakTranslationTrial A k n s r),
    D.HasCanonicalAngular → ∀ (i : Fin n),
    D.height = dirDeriv (tangentDir i) T.height → D.center = dirDeriv (tangentDir i) T.center →
    D.label = dirDeriv (tangentDir i) T.label → ∀ (f : Point n → SimonMixedSourceRange A k s),
    ContDiffOn ℝ 1 f (cylinder n R) →
    MinimalLinearSystemOn A k R T.height (fun p => (f p).1.val) T.center (fun p => (f p).2.1)
      T.label (fun p => (f p).2.2) → stationarySourceNorm A k α R f < ⊤ → T.mixedSeminorm α < ⊤ →
    stationarySourceNorm A k α R (dirDeriv (tangentDir i) f) < ⊤ →
    D.mixedSeminorm α ≤ (C : ℝ≥0∞) * (stationarySourceNorm A k α R (dirDeriv (tangentDir i) f) +
      ENNReal.ofReal ((R-r)⁻¹) * T.mixedSeminorm α)

theorem exists_controlsTangentialDerivative (l m n s : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : (l:ℝ)/2+2 < (s:ℝ)) (Γ : Set (Vec (l+1+m))) (σ : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (α : ℝ≥0) (hα : 0 < α) :
    ∃ C : ℝ≥0, ∀ A : LinkAtlas l Γ, is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A (l+1) αsp → (α:ℝ) < min σ αsp →
        ControlsTangentialDerivative A (l+1) n s α C := by
  obtain ⟨C,hC⟩ := proposition_2_11_proved l m n s hl hm hn hs Γ σ hσ₀ hσ₁ α hα
  refine ⟨C,?_⟩
  intro A hA αsp hsp hαsp r R hr hrR hR T D hcan i hH h₀ h₁ f hf sys hY hX hY'
  have hs₂ : 2 ≤ s := by
    by_contra! h
    have h' : (s:ℝ) ≤ 1 := by exact_mod_cast (show s ≤ 1 by omega)
    linarith only [hs,h',Nat.cast_nonneg (α := ℝ) l]
  have sphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hA.1.2.1 θ.property)
  let k := l+1
  let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A sphere k
  let : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.completeSpace ℝ _
  let : CompleteSpace (LinkSobolev A s) := isClosed_closure.completeSpace_coe
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  let Ω := cylinderOpens n R
  let w := tangentDir i
  have hw := TauCeti.hasWeakFDerivOn_iff.mp (hf.hasWeakFDerivOn_fderiv (μ := volume) (Ω := Ω)) w
  let PH : SimonMixedSourceRange A k s →L[ℝ] LinkSobolev A s :=
    (simonPhysicalHighSobolevSpace A k s).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)
  let P₀ : SimonMixedSourceRange A k s →L[ℝ] Vec (k+m) :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let P₁ : SimonMixedSourceRange A k s →L[ℝ] ↥(linkDegreeOneSubspace A k) :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  obtain ⟨U,M,H,hBl,hEst⟩ := (hC A hA αsp hsp hαsp hr hrR hR T.height (PH ∘ f) T.center
    (P₀ ∘ f) T.label (P₁ ∘ f) T.angularGradient T.mixedHessian T.angularHessian sys (T.blocks hs₂)
    hY hX i).2 (PH ∘ dirDeriv w f) (P₀ ∘ dirDeriv w f) (P₁ ∘ dirDeriv w f)
      (hw.clm_comp PH) (hw.clm_comp P₀) (hw.clm_comp P₁) hY'
  rw [← hH,← h₀,← h₁] at hEst
  rw [← hH] at hBl
  exact (hcan.mixedSeminorm_le_of_blocks hs₂ α U M H (fun p hp => (hBl p hp).2)).trans hEst

end
end Schauder.Analyticity
