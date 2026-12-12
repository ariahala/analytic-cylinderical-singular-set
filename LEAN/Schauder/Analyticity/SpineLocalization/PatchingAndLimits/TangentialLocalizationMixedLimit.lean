import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedSummands
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationAngularLimit
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationHolderLimitBound

/-!
# Closure of the mixed norm under convergence of the base jets
-/

namespace Schauder.Analyticity

open Filter Set
open scoped ENNReal NNReal Topology

variable {l d n s : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 850000 in
private theorem cylMinimalXOn_le_ten_mul_of_summands
    (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ) (B : ℝ≥0)
    (wH : Point n → LinkSobolev A s) (w₀ : Point n → Vec d)
    (w₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s)
    (hq : (cylHolder α R fun p => p.1⁻¹ • wH p) ≤ (B : ℝ≥0∞))
    (hgH : (cylHolder α R fun p => WithLp.toLp 2 (cylGradient wH p, U p)) ≤ ((B + B : ℝ≥0) : ℝ≥0∞))
    (hjH : (cylHolder α R fun p => WithLp.toLp 2 (weightedHessian wH p,
      WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))) ≤ ((B + B : ℝ≥0) : ℝ≥0∞))
    (hg₀ : cylHolder α R (cylGradient w₀) ≤ (B : ℝ≥0∞))
    (hj₀ : cylHolder α R (weightedHessian w₀) ≤ (B : ℝ≥0∞))
    (hv₁ : cylHolder α R w₁ ≤ (B : ℝ≥0∞))
    (hg₁ : cylHolder α R (rCylGradient w₁) ≤ (B : ℝ≥0∞))
    (hj₁ : cylHolder α R (rSqCylHessian w₁) ≤ (B : ℝ≥0∞)) :
    cylMinimalXOn A k α 1 (cylinder n R) wH w₀ w₁ U M H ≤ 10 * (B : ℝ≥0∞) := by
  let b : ℝ≥0∞ := (B : ℝ≥0∞)
  let c : ℝ≥0∞ := ((B + B : ℝ≥0) : ℝ≥0∞)
  calc
    _ ≤ b + c + c + b + b + b + b + b := by
      simp only [cylMinimalXOn, cylScaledHolderOn_one_cylinder]
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
        (add_le_add hq hgH) hjH) hg₀) hj₀) hv₁) hg₁) hj₁
    _ = _ := by
      simp only [b, c, ENNReal.coe_add]
      ring

private theorem cylHolder_le_of_bounded_jet_sequence {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (u : ℕ → Point n → E) (v : Point n → E) (B : ℝ≥0∞)
    (hV : ∀ p ∈ cylinder n R, Tendsto (fun i => u i p) atTop (𝓝 (v p)))
    (hU : ∀ i, cylHolder α R (u i) ≤ B) : cylHolder α R v ≤ B :=
  cylHolder_le_of_eventually_le_of_pointwise_tendsto atTop α R hV (Eventually.of_forall hU)

set_option maxHeartbeats 1000000 in
private theorem cylHolder_low_jets_of_tendsto
    (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ) (B : ℝ≥0∞)
    (z₀ : ℕ → Point n → Vec d) (w₀ : Point n → Vec d)
    (z₁ : ℕ → Point n → ↥(linkDegreeOneSubspace A k)) (w₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (hTerm : ∀ i, cylHolder α R (cylGradient (z₀ i)) ≤ B ∧
      cylHolder α R (weightedHessian (z₀ i)) ≤ B ∧ cylHolder α R (z₁ i) ≤ B ∧
      cylHolder α R (rCylGradient (z₁ i)) ≤ B ∧ cylHolder α R (rSqCylHessian (z₁ i)) ≤ B)
    (hG₀ : ∀ p ∈ cylinder n R, Tendsto (fun i => cylGradient (z₀ i) p) atTop (𝓝 (cylGradient w₀ p)))
    (hJ₀ : ∀ p ∈ cylinder n R, Tendsto (fun i => weightedHessian (z₀ i) p) atTop (𝓝 (weightedHessian w₀ p)))
    (hV₁ : ∀ p ∈ cylinder n R, Tendsto (fun i => z₁ i p) atTop (𝓝 (w₁ p)))
    (hG₁ : ∀ p ∈ cylinder n R, Tendsto (fun i => cylGradient (z₁ i) p) atTop (𝓝 (cylGradient w₁ p)))
    (hJ₁ : ∀ p ∈ cylinder n R, Tendsto (fun i => weightedHessian (z₁ i) p) atTop (𝓝 (weightedHessian w₁ p))) :
    cylHolder α R (cylGradient w₀) ≤ B ∧ cylHolder α R (weightedHessian w₀) ≤ B ∧
      cylHolder α R w₁ ≤ B ∧ cylHolder α R (rCylGradient w₁) ≤ B ∧ cylHolder α R (rSqCylHessian w₁) ≤ B := by
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) => E)) :=
    PiLp.normedSpace 2 ℝ (fun _ : Fin (n + 1) => E)
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => E))) :=
    PiLp.normedSpace 2 ℝ (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => E))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact cylHolder_le_of_bounded_jet_sequence α R (fun i => cylGradient (z₀ i)) (cylGradient w₀) B
      hG₀ (fun i => (hTerm i).1)
  · exact cylHolder_le_of_bounded_jet_sequence α R (fun i => weightedHessian (z₀ i)) (weightedHessian w₀) B
      hJ₀ (fun i => (hTerm i).2.1)
  · exact cylHolder_le_of_bounded_jet_sequence α R z₁ w₁ B hV₁ (fun i => (hTerm i).2.2.1)
  · refine cylHolder_le_of_bounded_jet_sequence α R (fun i => rCylGradient (z₁ i)) (rCylGradient w₁) B
      ?_ (fun i => (hTerm i).2.2.2.1)
    intro p hp
    exact (hG₁ p hp).const_smul p.1
  · refine cylHolder_le_of_bounded_jet_sequence α R (fun i => rSqCylHessian (z₁ i)) (rSqCylHessian w₁) B
      ?_ (fun i => (hTerm i).2.2.2.2)
    intro p hp
    exact (hJ₁ p hp).const_smul p.1

set_option maxHeartbeats 2200000 in
/-- Pointwise strong convergence of the base jets suffices for the limiting
solution to have the angular witnesses and a finite mixed norm. -/
theorem exists_cylMinimalXOn_le_of_tendsto_jets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (k : ℕ) (α : ℝ≥0) (R : ℝ) (B : ℝ≥0)
    (zH : ℕ → Point n → LinkSobolev A s) (wH : Point n → LinkSobolev A s)
    (z₀ : ℕ → Point n → Vec d) (w₀ : Point n → Vec d)
    (z₁ : ℕ → Point n → ↥(linkDegreeOneSubspace A k)) (w₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (U : ℕ → Point n → LinkTensorSobolev A 1 s)
    (M : ℕ → Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : ℕ → Point n → LinkTensorSobolev A 2 s)
    (hBlocks : ∀ i p, p ∈ cylinder n R → has_cone_angular_blocks A hs (zH i)
      (fun x => x.1⁻¹ • zH i x) p (U i p) (M i p) (H i p))
    (hX : ∀ i, cylMinimalXOn A k α 1 (cylinder n R) (zH i) (z₀ i) (z₁ i) (U i) (M i) (H i) ≤ (B : ℝ≥0∞))
    (hVh : ∀ p ∈ cylinder n R, Tendsto (fun i => zH i p) atTop (𝓝 (wH p)))
    (hGh : ∀ p ∈ cylinder n R, Tendsto (fun i => cylGradient (zH i) p) atTop (𝓝 (cylGradient wH p)))
    (hJh : ∀ p ∈ cylinder n R, Tendsto (fun i => weightedHessian (zH i) p) atTop (𝓝 (weightedHessian wH p)))
    (hG₀ : ∀ p ∈ cylinder n R, Tendsto (fun i => cylGradient (z₀ i) p) atTop (𝓝 (cylGradient w₀ p)))
    (hJ₀ : ∀ p ∈ cylinder n R, Tendsto (fun i => weightedHessian (z₀ i) p) atTop (𝓝 (weightedHessian w₀ p)))
    (hV₁ : ∀ p ∈ cylinder n R, Tendsto (fun i => z₁ i p) atTop (𝓝 (w₁ p)))
    (hG₁ : ∀ p ∈ cylinder n R, Tendsto (fun i => cylGradient (z₁ i) p) atTop (𝓝 (cylGradient w₁ p)))
    (hJ₁ : ∀ p ∈ cylinder n R, Tendsto (fun i => weightedHessian (z₁ i) p) atTop (𝓝 (weightedHessian w₁ p))) :
    ∃ (U' : Point n → LinkTensorSobolev A 1 s)
      (M' : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
      (H' : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R, has_cone_angular_blocks A hs wH (fun x => x.1⁻¹ • wH x) p
        (U' p) (M' p) (H' p)) ∧
      cylMinimalXOn A k α 1 (cylinder n R) wH w₀ w₁ U' M' H' ≤ 10 * (B : ℝ≥0∞) := by
  have hTerm (i : ℕ) := cylMinimalXOn_summands_le (n := n) (s := s) A k α R
    (zH := zH i) (z₀ := z₀ i) (z₁ := z₁ i) (U := U i) (M := M i) (H := H i) (hX i)
  have hq (p : Point n) (hp : p ∈ cylinder n R) :
      Tendsto (fun i => p.1⁻¹ • zH i p) atTop (𝓝 (p.1⁻¹ • wH p)) := (hVh p hp).const_smul p.1⁻¹
  obtain ⟨U', M', H', hA, hG, hJ⟩ := exists_angularBlocks_of_tendsto_base_jets A hsphere hs α R B
    zH wH U M H hBlocks hq hGh hJh (fun i => (hTerm i).2.1) (fun i => (hTerm i).2.2.1)
  have ha : (cylHolder α R fun p => p.1⁻¹ • wH p) ≤ (B : ℝ≥0∞) :=
    cylHolder_le_of_bounded_jet_sequence α R (fun i p => p.1⁻¹ • zH i p) (fun p => p.1⁻¹ • wH p)
      (B : ℝ≥0∞) hq (fun i => (hTerm i).1)
  obtain ⟨hd, he, hf, hg, hh⟩ := cylHolder_low_jets_of_tendsto A k α R B z₀ w₀ z₁ w₁
    (fun i => (hTerm i).2.2.2) hG₀ hJ₀ hV₁ hG₁ hJ₁
  exact ⟨U', M', H', hA,
    cylMinimalXOn_le_ten_mul_of_summands A k α R B wH w₀ w₁ U' M' H' ha hG hJ hd he hf hg hh⟩

end Schauder.Analyticity
