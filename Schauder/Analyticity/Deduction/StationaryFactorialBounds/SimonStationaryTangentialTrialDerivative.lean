import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrial
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationMixedLimit
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPhysicalDerivativeLimit
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationHighLimit

/-! # Physical derivative trials obtained from uniform quotient estimates -/

namespace Schauder.Analyticity.SimonWeakTranslationTrial

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R S : ℝ}

/-- The differentiated field has a continuous weak two-jet, and both weighted base
arrays of its difference quotients converge pointwise to the corresponding arrays. -/
def AxialTwoJetLimit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Vec n)
    (t : ℕ → ℝ) (R : ℝ) (u : Point n → E) : Prop :=
  ContDiffOn ℝ 2 (dirDeriv (0,v) u) (cylinder n R) ∧
    (∀ p ∈ cylinder n R, Tendsto (fun j => cylGradient (tangentialDiffQuot (t j) v u) p) atTop
      (𝓝 (cylGradient (dirDeriv (0,v) u) p))) ∧
    (∀ p ∈ cylinder n R, Tendsto (fun j => weightedHessian (tangentialDiffQuot (t j) v u) p) atTop
      (𝓝 (weightedHessian (dirDeriv (0,v) u) p)))

set_option maxHeartbeats 2000000 in
theorem axialDerivativeTrial_jet_limits (T : SimonWeakTranslationTrial A k n s S)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : Vec n) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) (hfit : ∀ i, ‖t i • v‖ + R ≤ S)
    (α B : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hX : ∀ i, (T.diffQuotTrial hs (t i) v (hfit i)).mixedSeminorm α ≤ (B : ℝ≥0∞)) :
    AxialTwoJetLimit v t R T.height ∧ AxialTwoJetLimit v t R T.center ∧ AxialTwoJetLimit v t R T.label := by
  let : CompleteSpace (LinkSobolev A s) := isClosed_closure.completeSpace_coe
  let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  let : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.completeSpace ℝ _
  let Q (i : ℕ) := T.diffQuotTrial hs (t i) v (hfit i)
  let qH (i : ℕ) := tangentialDiffQuot (t i) v T.height
  let q₀ (i : ℕ) := tangentialDiffQuot (t i) v T.center
  let q₁ (i : ℕ) := tangentialDiffQuot (t i) v T.label
  have hRS := (le_add_of_nonneg_left (norm_nonneg _)).trans (hfit 0)
  have hTerms (i : ℕ) := cylMinimalXOn_summands_le (n := n) (s := s) A k α R (hX i)
  obtain ⟨hH, hGh, hJh⟩ := contDiffOn_axialDerivative_of_quotient_jet_bounds v ht hfit T.contDiffOn_height
    hRS α B hα hα₁ 0
    (fun i => by simpa only [pow_zero, one_smul] using
      (cylHolder_fst_le α R (cylGradient (qH i)) (Q i).angularGradient).trans (hTerms i).2.1)
    (fun i => by simpa only [pow_zero, one_smul] using
      (cylHolder_fst_le α R (weightedHessian (qH i)) (fun p => WithLp.toLp 2 ((Q i).mixedHessian p,
        WithLp.toLp 2 ((Q i).mixedHessian p, (Q i).angularHessian p)))).trans (hTerms i).2.2.1)
  obtain ⟨hC, hG₀, hJ₀⟩ := contDiffOn_axialDerivative_of_quotient_jet_bounds v ht hfit T.contDiffOn_center
    hRS α B hα hα₁ 0 (fun i => by simp only [pow_zero, one_smul]; exact (hTerms i).2.2.2.1)
    (fun i => by simp only [pow_zero, one_smul]; exact (hTerms i).2.2.2.2.1)
  obtain ⟨hL, hG₁, hJ₁⟩ := contDiffOn_axialDerivative_of_quotient_jet_bounds v ht hfit T.contDiffOn_label
    hRS α B hα hα₁ 1 (fun i => by
      simp only [pow_one]
      exact (hTerms i).2.2.2.2.2.2.1) (fun i => by
      simp only [pow_one]
      exact (hTerms i).2.2.2.2.2.2.2)
  exact ⟨⟨hH,hGh,hJh⟩,⟨hC,hG₀,hJ₀⟩,hL,hG₁,hJ₁⟩

set_option maxHeartbeats 2000000 in
/-- Axial compactness produces a new weak trial with the actual derivative in each physical
unknown and an eight-term mixed bound on the entire smaller cylinder. -/
theorem exists_axialDerivativeTrial_of_diffQuotTrial_bound (T : SimonWeakTranslationTrial A k n s S)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s) (v : Vec n) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) (hfit : ∀ i, ‖t i • v‖ + R ≤ S)
    (α B : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1)
    (hX : ∀ i, (T.diffQuotTrial hs (t i) v (hfit i)).mixedSeminorm α ≤ (B : ℝ≥0∞)) :
    ∃ D : SimonWeakTranslationTrial A k n s R,
      D.height = dirDeriv (0,v) T.height ∧ D.center = dirDeriv (0,v) T.center ∧
      D.label = dirDeriv (0,v) T.label ∧ D.mixedSeminorm α ≤ 10 * (B : ℝ≥0∞) := by
  let : CompleteSpace (LinkSobolev A s) := isClosed_closure.completeSpace_coe
  let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  let : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.completeSpace ℝ _
  let Q (i : ℕ) := T.diffQuotTrial hs (t i) v (hfit i)
  let qH (i : ℕ) := tangentialDiffQuot (t i) v T.height
  let q₀ (i : ℕ) := tangentialDiffQuot (t i) v T.center
  let q₁ (i : ℕ) := tangentialDiffQuot (t i) v T.label
  have hRS := (le_add_of_nonneg_left (norm_nonneg _)).trans (hfit 0)
  obtain ⟨⟨hH,hGh,hJh⟩,⟨hC,hG₀,hJ₀⟩,hL,hG₁,hJ₁⟩ :=
    T.axialDerivativeTrial_jet_limits hs v ht hfit α B hα hα₁ hX
  have hSub : cylinder n R ⊆ cylinder n S := prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  have hVal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Point n → E}
      (hz : ContDiffOn ℝ 2 z (cylinder n S)) (p : Point n) (hp : p ∈ cylinder n R) :=
    tendsto_tangentialDiffQuot_sequence_at v ht
      ((hz.contDiffAt ((cylinderOpens n S).isOpen.mem_nhds (hSub hp))).differentiableAt (by decide))
  obtain ⟨U, M, H, hA, hB⟩ := exists_cylMinimalXOn_le_of_tendsto_jets A hs hs₂ k α R B
    qH (dirDeriv (0, v) T.height) q₀ (dirDeriv (0, v) T.center) q₁ (dirDeriv (0, v) T.label)
    (fun i => (Q i).angularGradient) (fun i => (Q i).mixedHessian) (fun i => (Q i).angularHessian)
    (fun i => (Q i).blocks hs₂) hX (hVal T.contDiffOn_height) hGh hJh hG₀ hJ₀
    (hVal T.contDiffOn_label) hG₁ hJ₁
  let D : SimonWeakTranslationTrial A k n s R := {
    height := dirDeriv (0,v) T.height
    center := dirDeriv (0,v) T.center
    label := dirDeriv (0,v) T.label
    angularGradient := U
    mixedHessian := M
    angularHessian := H
    high := fun p hp => is_high_link_section_of_tendsto A k (hVal T.contDiffOn_height p hp)
      (Eventually.of_forall fun i => (Q i).high p hp)
    weakHeight := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr hH
    weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr hC
    weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr hL
    blocks := fun _ => hA }
  exact ⟨D,rfl,rfl,rfl,hB⟩

end
end Schauder.Analyticity.SimonWeakTranslationTrial
