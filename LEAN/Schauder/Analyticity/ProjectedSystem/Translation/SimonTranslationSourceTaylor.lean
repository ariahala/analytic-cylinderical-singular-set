import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceCylinder
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceTaylorBalance

/-! # The signed translation forcing of a compact trial -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- Near the reference cylinder the signed translation source is the negative
Gram-normalized scaled divergence of the flux Taylor remainder. -/
theorem HasSimonGaugeModelGeometry.eventually_translationSource_eq_neg_fluxRemainder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkl : k = l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (chart : NormalizedLinkChart A k) (u : SimonCompactJacobiTest A hs k K) (p : Point n)
    (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R) :
    ∀ᶠ s : ℝ in 𝓝 0,
      simonTranslationSource A hs D v hkl (by omega) hcone
        (s • u.translation) (s • u.label) (s • u.field) p =
        -((simonTranslationGramEquiv A hs (by omega) hcone).symm
          (simonJacobiCurrentVector fun w =>
            (∑ j, dirDeriv (coordDir n j) (simonTranslationTrialFluxRemainder D v hkl u j w s) p) /
              p.1^(k-2))) := by
  let z : chart.domain := ⟨0, chart.zero_mem⟩
  have hz : v z.val = (chart.height z).val := hv.trans chart.height_zero.symm
  have hmodel : simonTranslationSource A hs D v hkl (by omega) hcone
      (0 : Point n → Vec d) (0 : Point n → linkDegreeOneSubspace A k)
      (0 : Point n → C(Γ,Vec d)) p = 0 := by
    simpa only [z, Pi.zero_def] using
      congrFun (hg.translationSource_constantCylinder hU D chart hkl (by omega) hcone 0 z h₀ hz) p
  filter_upwards [hg.eventually_translationSource_sub_model_eq_fluxRemainder hU h₀ hv hcone hk hkl
    R hK hKR D u p hp] with s h
  simpa only [hmodel, zero_sub] using h

end
end Schauder.Analyticity
