import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactJacobiPolarization
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiCylinder

/-! # Linearization of the physical weak balances at the reference cone -/

namespace Schauder.Analyticity
open Set MeasureTheory Metric Filter
open scoped ContDiff InnerProductSpace
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- The physical Gram first variation at a perturbed field differentiates at
the reference cylinder to the sum of the three model currents, tested with
an arbitrary smooth compactly supported translation, label and high field. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_threePhysicalJacobiCurrents
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u w : SimonCompactJacobiTest A hs k K) :
    HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v (Ioo (0:ℝ) R ×ˢ ball 0 R) (s • u.translation) w.translation
      (s • u.label) w.label (s • u.field) w.field)
      (∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, simonThreeJacobiCurrents u w p) 0 := by
  suffices h : HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v K (s • u.translation) w.translation
      (s • u.label) w.label (s • u.field) w.field)
      (∫ p in Ioo (0:ℝ) R ×ˢ ball 0 R, simonThreeJacobiCurrents u w p) 0 by
    exact h.congr_of_eventuallyEq (Eventually.of_forall (simonPhysicalWeakAreaVariation_eq_of_support D
      u.translation w.translation u.label w.label u.field w.field (measurableSet_Ioo.prod isOpen_ball.measurableSet)
      hKR u.translationSupport w.translationSupport u.labelSupport w.labelSupport
      (u.field_support hK.isClosed) (w.field_support hK.isClosed)))
  apply (hg.hasDerivAt_simonPhysicalWeakAreaVariation hU h₀ hv D u.translation w.translation
    u.label w.label u.field w.field hK.measurableSet Subset.rfl hK (fun p hp => (hKR hp).1.1)
    (fun _ _ => u.smoothTranslation.contDiffAt.of_le (by simp))
    (fun _ _ => w.smoothTranslation.contDiffAt.of_le (by simp))
    (fun _ _ => u.smoothLabel.contDiffAt.of_le (by simp)) (fun _ _ => w.smoothLabel.contDiffAt.of_le (by simp))
    (fun i p _ x hx => ((u.smoothHeight i).contDiffAt ((isOpen_univ.prod (A.param i).open_source).mem_nhds
      ⟨mem_univ p,hx⟩)).of_le (by simp))
    (fun i p _ x hx => ((w.smoothHeight i).contDiffAt ((isOpen_univ.prod (A.param i).open_source).mem_nhds
      ⟨mem_univ p,hx⟩)).of_le (by simp))).congr_deriv
  exact hg.polarize_compactTestHessians hU h₀ hv hmin hk hkl R hK hKR u w

end
end Schauder.Analyticity
