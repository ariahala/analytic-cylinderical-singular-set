import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxWeights
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonFiniteCoverAreaCovectors

/-! # A single normalized link family and area covector on closed chart cores -/

namespace Schauder.Analyticity

open Set Metric Module
open scoped BesselPotentialSpace NNReal Topology

set_option synthInstance.maxSize 256 in
set_option maxSynthPendingDepth 4 in
set_option maxRecDepth 1100 in
set_option maxHeartbeats 5200000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The normalized family agreeing with Simon's chart has analytic density covectors
whose Sobolev representatives evaluate exactly on every closed core of a common cover. -/
theorem exists_normalizedFamily_closedCoreAreaCovectors
    {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) (hint : DegreeOneIntegrable A k)
    (m n : ℕ) (hm : finrank ℝ (Vec l) < 2 * (m : ℝ)) :
    let E := ↥(linkDegreeOneSubspace A k)
    let J := SimonAreaFirstJet E n d l
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ) (D : AnnularChartCover A)
      (r : ℝ) (F : Fin D.count → J → H^{(m : ℝ)}(Vec l)),
      let v := fun b => holderHeightSection C (V b)
      0 < ρ ∧ v 0 = 0 ∧
      (∀ b ∈ ball 0 ρ, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
      (∀ chart : NormalizedLinkChart A k, ∃ O : Set E, IsOpen O ∧ 0 ∈ O ∧
        O ⊆ chart.domain ∧ O ⊆ ball 0 ρ ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = v b.val) ∧
      0 < r ∧ (∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r)) ∧
      ∀ i, ∀ j ∈ ball (0 : J) r, ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ z : J,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) j z)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) j z := by
  intro E J
  obtain ⟨V,ρ,hρ,hv,_,hminV,halign,hfields⟩ :=
    exists_normalizedMinimalLinkFamily_analyticDirectionPolarChartFields_identifying_normalizedCharts
      C hsphere hk hmin hα hα₁ hint
  let v (b : E) := holderHeightSection C (V b)
  obtain ⟨D,t,_,_,F,ht,_,_,hF⟩ := exists_sobolevAreaCovectors_on_finite_cover C hsphere hk hα₁.le
    m n hm isOpen_ball (mem_ball_self hρ) v hv (hfields m)
  obtain ⟨D',parent,hIndex,hNest⟩ := D.exists_inner_closedChartCore_subset
  refine ⟨V,ρ,D',t,fun i => F (parent i),hρ,hv,hminV,halign,ht,fun i => (hF (parent i)).2.2.1,?_⟩
  intro i j hj x hx z
  rw [hIndex i]
  exact (hF (parent i)).2.2.2.2.2 j hj x (hNest i hx) z

end Schauder.Analyticity
