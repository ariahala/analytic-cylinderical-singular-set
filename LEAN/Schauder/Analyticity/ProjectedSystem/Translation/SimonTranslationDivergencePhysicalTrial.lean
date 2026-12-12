import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceTrial
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialHighProjection
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxInputs

/-! # The physical Simon slice as a translation trial -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

private def scaleSmoothNormalSection (r : ℝ) (u : SmoothNormalSection A) :
    SmoothNormalSection A :=
  ⟨fun θ => r • u.val θ, fun i m => (u.property i m).const_smul r⟩

set_option maxHeartbeats 1200000 in
/-- On the inner cylinder, the actual physical gauge and height form a
translation trial. The high condition follows from the solved gauge moments. -/
def SimonPhysicalSlice.translationTrial
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ) :
    SimonTranslationTrial A hsphere k n (τ/16) := by
  classical
  have haveSection (p : Point n) (hp : p ∈ cylinder n (τ/16)) :
      ∃ w : SmoothNormalSection A, ∀ θ, (w.val θ).val = P.height p θ := by
    obtain ⟨u,_,hu⟩ := P.exists_dividedHeightSection hτ 0 hχ hp
    refine ⟨scaleSmoothNormalSection p.1 u, fun θ => ?_⟩
    change p.1 • (u.val θ).val = P.height p θ
    rw [hu θ]
    exact smul_inv_smul₀ hp.1.1.ne' (P.height p θ)
  let sections (p : Point n) : SmoothNormalSection A :=
    if hp : p ∈ cylinder n (τ/16) then (haveSection p hp).choose
    else ⟨fun _ => 0, fun _ _ => contDiffOn_const⟩
  have hsections (p : Point n) (hp : p ∈ cylinder n (τ/16)) :
      ∀ θ, ((sections p).val θ).val = P.height p θ := by
    have he : sections p = (haveSection p hp).choose := by
      unfold sections
      exact dite_eq_left hp
    rw [he]
    exact (haveSection p hp).choose_spec
  refine
    { center := Prod.fst ∘ P.gauge
      label := Prod.snd ∘ P.gauge
      field := P.height
      heightSection := sections
      smoothCenter := (P.gauge_contDiffOn_cylinder hτ).fst
      smoothLabel := (P.gauge_contDiffOn_cylinder hτ).snd
      smoothFieldChart := fun i => (P.height_chart_smooth i).mono
        (prod_mono (cylinder_subset_simonAnnularBaseBalls hτ) subset_rfl)
      heightSection_eq := hsections
      high := ?_ }
  intro p hp
  let c : SimonAnnularCenter n τ := ⟨p, hp.1, ball_subset_ball (by linarith only [hτ]) hp.2⟩
  have hm := (P.dividedHeight_normalized c).2
  change unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (P.dividedHeight p)) = 0 at hm
  have hrad : P.height p = p.1 • P.dividedHeight p :=
    (smul_inv_smul₀ hp.1.1.ne' (P.height p)).symm
  apply is_high_smoothLinkSobolev_of_gaugeMoments_zero A hsphere k 0 (sections p) (P.height p)
    (fun θ => (hsections p hp θ).symm)
  rw [hrad, map_smul, map_smul, hm, smul_zero]

/-- The trial uses the same Sobolev height as the physical initial estimate. -/
theorem SimonPhysicalSlice.translationTrial_sobolevHeight
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ) (s : ℕ) :
    (P.translationTrial hτ hχ).sobolevHeight s = P.sobolevHeight s := rfl

end
end Schauder.Analyticity
