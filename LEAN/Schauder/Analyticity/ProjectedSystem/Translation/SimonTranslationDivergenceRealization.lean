import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceTrial
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceTrialJet
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputsDerivative
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceFullMoment

/-! # Realization of a smooth trial and its weighted derivatives on the angular cover -/

namespace Schauder.Analyticity.SimonTranslationTrial

open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff Topology

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {R : ℝ}

variable (T : SimonTranslationTrial A hs k n R) (D : AnnularChartCover A)
  (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
  (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))

/-- The chart array of the normalized first jet of the trial. -/
def jetInput := D.translationDivergenceJetInput hs e hm T.center T.label (T.lift (s+3))
  (T.weightedGradient (s+2))

/-- The arrays of radius-weighted base derivatives in the same chart Sobolev space. -/
def baseInput := D.translationDivergenceBaseInput hs e hm (T.sobolevHeight (s+1)) T.center T.label
  (T.weightedGradient (s+2))

variable [CompactSpace Γ]

set_option maxHeartbeats 1600000 in
/-- Scalar evaluations on every chart core recover all components of the actual covariant
jet of the trial. -/
theorem represents_jetInput (ξ : SimonFluxCoordinate b₀ n d l →
    SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z)
    {p : Point n} (hp : p ∈ cylinder n R) :
    RepresentsTranslationJet D hm ξ (T.jetInput D e hm p)
      (fun i x => simonTranslationCovariantTrialJet A T.center T.label T.field p (D.index i) x) := by
  obtain ⟨χ,g,hQ,hG,hχ,hg⟩ := T.exists_representatives (s+3) (s+2) hp
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hH (θ : Γ) : DifferentiableAt ℝ (fun y => T.field y θ) p :=
    (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).differentiableAt.comp p
      ((T.smoothField.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp))
  intro i x hx
  let Z := simonTranslationCovariantTrialJet A T.center T.label T.field p (D.index i) x
  have hz := simonTranslationCovariantTrialJet_eq_triple hs T.center T.label T.field hp.1.1 χ g
    hχ hg hH (D.index i) (closedBall_subset_simonAngularSource D i hx)
  have hcoord (t : SimonFluxCoordinate b₀ n d l) :
      chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (T.jetInput D e hm p i t) =
        (simonFluxJetCoordinates e Z t : ℂ) := by
    rw [show Z = _ from hz]
    exact D.translationDivergenceJetInput_eval hs e hm T.center T.label (T.lift (s+3))
      (T.weightedGradient (s+2)) p χ g hQ hG i hx t
  constructor
  · intro t
    exact (congrArg (fun z : ℂ => (z.re : ℂ)) (hcoord t)).trans
      ((congrArg (fun r : ℝ => (r : ℂ)) (Complex.ofReal_re _)).trans (hcoord t).symm)
  · change chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ (T.jetInput D e hm p i) x = Z
    simp only [chartBesselRealJet,hcoord,Complex.ofReal_re,hξ]

/-- The differentiated input used by the nonlinear estimate equals the weighted
directional derivative of the actual chart array at every positive cylinder point. -/
theorem jetInput_derivative {p : Point n} (hp : p ∈ cylinder n R) (j : Fin (n+1)) :
    DifferentiableAt ℝ (T.jetInput D e hm) p ∧
      T.baseInput D e hm p j = p.1 • dirDeriv (coordDir n j) (T.jetInput D e hm) p := by
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  exact D.translationDivergenceBaseInput_eq_weighted_derivative hs e hm (T.sobolevHeight (s+1))
    T.center T.label (T.lift (s+3)) (T.weightedGradient (s+2)) hp
    ((T.smoothCenter.contDiffAt (hopen.mem_nhds hp)).of_le (by simp))
    ((T.smoothLabel.contDiffAt (hopen.mem_nhds hp)).of_le (by simp))
    ((T.smooth_divided_sobolevHeight (s+1)).of_le (by simp))
    (fun _ hy => T.lower_lift_eq_divided_sobolevHeight (by omega) hy)
    (fun _ hy j => T.lower_weightedGradient_eq_rCylGradient (by omega) hy j)
    (T.differentiableAt_lower_lift (by omega) hp) j

end
end Schauder.Analyticity.SimonTranslationTrial
