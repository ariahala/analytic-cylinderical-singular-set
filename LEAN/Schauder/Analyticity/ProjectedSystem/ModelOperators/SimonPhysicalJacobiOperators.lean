import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiModeTests
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen

/-! # The three classical Jacobi operators tested against physical variations -/

namespace Schauder.Analyticity
open Set MeasureTheory Metric
open scoped InnerProductSpace
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- The derivatives of the three physical first variations at the reference
cylinder have the signed classical representatives from Proposition 2.9. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_physicalJacobiOperators
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u w : SimonCompactJacobiTest A hs k K) :
    let V := Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R
    let H := fun p => (smoothLinkSobolev A hs 0 (u.height p)).val
    let W := fun p => (smoothLinkSobolev A hs 0 (w.height p)).val
    let J := fun p => (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (u.height p))).val
    (HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v V (s • u.translation) w.translation
      (s • u.label) 0 (s • u.field) 0)
      (-(∫ p in V, p.1^(k-2) * ⟪simonTranslationGramOperator A hs (p.1 • translationOp k u.translation p),
        w.translation p⟫_ℝ)) 0) ∧
    (HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v V (s • u.translation) 0
      (s • u.label) w.label (s • u.field) 0)
      (-(∫ p in V, p.1^(k-1) * ⟪p.1^2 • degreeOneOp k u.label p,w.label p⟫_ℝ)) 0) ∧
    HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v V (s • u.translation) 0
      (s • u.label) 0 (s • u.field) w.field)
      (-(∫ p in V, p.1^(k-2) * ⟪p.1 • (translationOp k H p - (p.1^2)⁻¹ • J p),W p⟫_ℝ)) 0 := by
  intro V H W J
  obtain ⟨ht,hb,hh⟩ := hg.hasDerivAt_physicalJacobiModeTests hU h₀ hv hmin hk hkl R hK hKR D u w
  have hV : MeasurableSet V := measurableSet_Ioo.prod isOpen_ball.measurableSet
  have hr (p : Point n) (hp : p ∈ V) : 0 < p.1 := hp.1.1
  exact ⟨ht.congr_deriv (simonTranslationJacobiPairing_green A hs hk u w hK hKR hV hr),
    hb.congr_deriv (simonDegreeOneJacobiPairing_green A hs hk u w hK hKR hV hr),
    hh.congr_deriv (simonHighJacobiPairing_green A hs hk u w hK hKR hr
      (hg.integrableOn_simonHighJacobiPairing_compactTest hU h₀ hv hmin hk hkl R hK hKR u w))⟩

end
end Schauder.Analyticity
