import Schauder.Analyticity.ProjectedSystem.HighMode.PhysicalSliceHighProjection
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNormPhysical
import Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationFixedEstimate

/-! # The physical Simon height takes values in the projected high subspace -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff
open private high_section_smul from Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationFixedEstimate

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- At a physical center the normalized root lies in the spherical normal fiber,
and the two defining moments of the actual divided height vanish. -/
theorem SimonPhysicalSlice.dividedHeight_normalized
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (c : SimonAnnularCenter n τ) :
    (∀ θ, P.dividedHeight c.val θ ∈ sphericalNormalFiber Γ θ) ∧
    unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (P.dividedHeight c.val)) = 0 := by
  obtain ⟨raw,_,hz⟩ := P.realizes c
  obtain ⟨_,z,_,hn,hroot⟩ := hz (1,0) (mem_ball_self (by norm_num))
  have h : z.normal = P.dividedHeight c.val := by
    simpa [annularRescaledHeight,spineRescale,SimonPhysicalSlice.dividedHeight] using hn
  rw [← h]
  exact ⟨fun θ => ((hroot.1 θ).2).1,hroot.2⟩

/-- The physical height belongs to the high subspace at every angular Sobolev
order, by the nonlinear slice equations at this very point. -/
theorem SimonPhysicalSlice.sobolevHeight_high
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (s : ℕ) (c : SimonAnnularCenter n τ) :
    is_high_link_section A k (P.sobolevHeight s c.val) := by
  apply high_section_smul
  have hsmooth := P.dividedHeight_smooth_on_ball c
  obtain ⟨hrep,_⟩ := (P.angular_estimate c s).canonical (χ c.spine) (hχ _) (fun p hp θ =>
    (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).contDiff.contDiffAt.comp p
      (hsmooth.contDiffAt (isOpen_ball.mem_nhds hp))) 0 (by decide)
  have hr := hrep c.val (mem_ball_self (div_pos c.property.1.1 (by norm_num)))
  have hlo : s ≤ s+2-0 := by omega
  have hlow := hr.lower hlo
  rw [hlow.eq_physicalAngularSobolevJet] at hlow
  exact hlow.is_high (P.dividedHeight_normalized c).2

/-- The actual height used by the unit-cylinder mixed norm is high everywhere
on that cylinder. -/
theorem SimonPhysicalSlice.unitSobolevHeight_high
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ) (hτ : 0 < τ)
    (s : ℕ) (p : Point n) (hp : p ∈ cylinder n 1) :
    is_high_link_section A k ((τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) p)) := by
  apply high_section_smul
  have hρ : 0 < τ/16 := by positivity
  have hc : spineRescale (0 : Vec n) (τ/16) p ∈ cylinder n (τ/16) :=
    mapsTo_spineRescale_cylinder _ hρ (by simp) hp
  apply P.sobolevHeight_high hχ s ⟨_,hc.1, ball_subset_ball (by linarith : τ/16 ≤ τ) hc.2⟩

end Schauder.Analyticity
