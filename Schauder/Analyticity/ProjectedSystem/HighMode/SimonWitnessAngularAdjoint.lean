import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularAdjoint
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWitnessAngularFlux

/-! # The angular adjoint on the canonical Simon slice -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped NNReal

variable {d l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option maxHeartbeats 1300000 in
/-- The stationary Simon witness has both the physical flux estimates and the
intrinsic angular adjoint in its scaled high-mode equation. The chart-divergence
field is continuous when angular order `s` permits point evaluation. -/
theorem SimonData.exists_physicalAngularAdjoint
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ)
    (s : ℕ) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ) := by push_cast; linarith
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (D : AnnularChartCover A) (A₁ A₂ : ℝ), 0 ≤ A₁ ∧ 0 ≤ A₂ ∧
      ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ (Cs : ℕ → ℝ) (C R J D₀ μ ε₀ : ℝ), 0 < μ ∧ 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        IsMultiplicityOneStationary (k+n) M → ∃ τ' ∈ Ioo (0 : ℝ) (τ/1024),
          SimonLinkFamilyAgreement chart U v b τ' ∧
          ∃ (q : ball (0 : Vec n) τ' → PhysicalAngularSlice Γ B)
            (S : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ' ε R C Cs q),
            (∀ p : SimonAnnularCenter n τ', (S.gauge p.val).2 ∈ U) ∧
            S.IsCanonicalAtScale μ ∧ S.EmbeddedRegularSlice (annularChartCover A) J D₀ ∧
            (∀ α : ℝ≥0, (α : ℝ) ≤ σ → S.HasAngularFluxEstimate D hk s hm α (A₁*ε) (A₂*ε^2)) ∧
            S.HasHighEquationAngularAdjoint (annularChartCover A) D hk s hs
              (by simpa only [Nat.cast_add,Nat.cast_one] using hm) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨D,A₁,A₂,h₁,h₂,U,v,hU,h₀,hv,hg,Cs,C,R,J,D₀,μ,e,hμ,he,hw⟩ :=
    SimonData.exists_physicalAngularFlux chart n hsphere hk hl hcone hint K hK bounds s hm
  refine ⟨D,A₁,A₂,h₁,h₂,U,v,hU,h₀,hv,hg,Cs,C,R,J,D₀,μ,e,hμ,he,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₁ hε hsml hData hM
  obtain ⟨r,hr,ha,q,P,hb,hcan,E,H⟩ := hw σ τ ε M Φ b hσ hσ₁ hτ hτ₁ hε hsml hData hM
  exact ⟨r,hr,ha,q,P,hb,hcan,E,H,E.highEquationAngularAdjoint_of_flux hM hk hU hg hb hr.1 s hs hm
    (H 0 (by simpa only [NNReal.coe_zero] using hσ.le))⟩

end Schauder.Analyticity
