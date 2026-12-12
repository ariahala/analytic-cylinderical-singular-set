import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCanonical
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationSourceDerivative

/-! # Canonical angular representatives under strong axial differentiation -/

namespace Schauder.Analyticity.SimonWeakTranslationTrial

open Filter
open scoped Topology

noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1800
set_option maxHeartbeats 1200000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R S : ℝ}

/-- The fixed-point equations for the angular representatives pass to the actual
strong derivative of the mixed field on a smaller cylinder. -/
theorem HasCanonicalAngular.axialDerivative {T : SimonWeakTranslationTrial A k n s S}
    {D : SimonWeakTranslationTrial A k n s R} (h : T.HasCanonicalAngular)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : Vec n) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) (hfit : ∀ i, ‖t i • v‖ + R ≤ S)
    (hDer : HasAxialDerivativeOn v R T.mixedArguments D.mixedArguments) :
    D.HasCanonicalAngular := by
  let Q (i : ℕ) := T.diffQuotTrial hs (t i) v (hfit i)
  intro p hp
  have hlim : Tendsto (fun i => (Q i).mixedArguments p) atTop (𝓝 (D.mixedArguments p)) := by
    have he : spineRescale ((0 : ℝ) • v) 1 p = p := by simp [spineRescale]
    have hq (i : ℕ) : (Q i).mixedArguments p = tangentialDiffQuot (t i) v T.mixedArguments p :=
      T.mixedArguments_diffQuotTrial hs (t i) v (hfit i) hp
    simpa only [hq, tangentialDiffQuot,
      Function.comp_def, zero_add, he] using (hDer p hp).tendsto_slope_zero.comp ht
  have hq (i : ℕ) := h.diffQuotTrial hs (t i) v (hfit i) p hp
  have fixed {b : ℕ} (P : SimonMixedArguments A k n s → LinkTensorSobolev A b s) (hP : Continuous P)
      (hf : ∀ i, stationaryTensorRep A b s (P ((Q i).mixedArguments p)) = P ((Q i).mixedArguments p)) :
      stationaryTensorRep A b s (P (D.mixedArguments p)) = P (D.mixedArguments p) :=
    (isClosed_eq (stationaryTensorRep A b s).continuous continuous_id).mem_of_tendsto
      (hP.continuousAt.tendsto.comp hlim) (Eventually.of_forall hf)
  exact ⟨fixed (fun w => w.1.1.2.ofLp.2) (by fun_prop) (fun i => (hq i).1),
    fun j => fixed (fun w => w.1.2.1.ofLp.2.ofLp.1 j) (by fun_prop) (fun i => (hq i).2.1 j),
    fixed (fun w => w.1.2.1.ofLp.2.ofLp.2.ofLp.2) (by fun_prop) (fun i => (hq i).2.2)⟩

end
end Schauder.Analyticity.SimonWeakTranslationTrial
