import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentityLocal
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentityCutoff

/-! # The off-shell translation source of a smooth admissible trial -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)}

/-- Local identification of the physical weighted Taylor flux with scalar moments
determines the signed translation source of every smooth admissible trial. -/
theorem HasSimonGaugeModelGeometry.translationSource_eq_neg_radial_add_divergence_of_basisMoments
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkl : k = l+1)
    (D : AnnularChartCover A) (chart : NormalizedLinkChart A k)
    {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (height : Point n → SmoothNormalSection A)
    (ha : ContDiffOn ℝ ∞ a Ω) (hb : ContDiffOn ℝ ∞ b Ω)
    (hH : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2))
      (Ω ×ˢ (A.param i).source))
    (hrep : ∀ q ∈ Ω, ∀ θ, ((height q).val θ).val = H q θ)
    (hhigh : ∀ q ∈ Ω, is_high_link_section A k (smoothLinkSobolev A hs 0 (height q)))
    {p : Point n} (hp : p ∈ Ω) (hr : 0 < p.1)
    (M : Fin (n+1) → Fin (Module.finrank ℝ (Vec d)) → Point n → ℝ)
    (hweight : ∀ j i, simonTranslationWeightedFluxRemainder D v hkl a b H j
      (stdOrthonormalBasis ℝ (Vec d) i) =ᶠ[𝓝 p] fun q => q.1 ^ l * M j i q)
    (hM : ∀ j i, DifferentiableAt ℝ (M j i) p) :
    simonTranslationSource A hs D v hkl (by omega) hcone a b H p =
      -((simonTranslationGramEquiv A hs (by omega) hcone).symm (∑ i,
        ((l : ℝ) * M 0 i p + p.1 * ∑ j, dirDeriv (coordDir n j) (M j i) p) •
          stdOrthonormalBasis ℝ (Vec d) i)) := by
  let R := max p.1 ‖p.2‖ + 1
  let B := Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R
  have hpB : p ∈ B := by
    refine ⟨⟨hr,lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)⟩,mem_ball_zero_iff.mpr ?_⟩
    exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hsub : Ω ∩ B ⊆ Ω := inter_subset_left
  obtain ⟨K,hK,hKΩ,u,hu,hb',hH'⟩ := exists_simonCompactJacobiTest_germ
    (hΩ.inter (isOpen_Ioo.prod isOpen_ball)) a b H height (ha.mono hsub) (hb.mono hsub)
    (fun i => (hH i).mono (Set.prod_mono hsub Subset.rfl))
    (fun q h => hrep q h.1) (fun q h => hhigh q h.1) (p := p) ⟨hp,hpB⟩
  have hrem (j) (i) : DifferentiableAt ℝ (simonTranslationWeightedFluxRemainder D v hkl a b H j
      (stdOrthonormalBasis ℝ (Vec d) i)) p :=
    ((differentiableAt_fst.pow l).mul (hM j i)).congr_of_eventuallyEq (hweight j i)
  rw [hg.translationSource_eq_neg_divergence_weightedFluxRemainder hU h₀ hv hcone hk hkl R D chart
    a b H p hpB hK (hKΩ.trans inter_subset_right) u hu hb' hH' hrem]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun c : ℝ => c • stdOrthonormalBasis ℝ (Vec d) i)
    (scaled_weighted_divergence_eq_radial_add hr (show 0 < l by omega) hkl
    (fun j => simonTranslationWeightedFluxRemainder D v hkl a b H j (stdOrthonormalBasis ℝ (Vec d) i))
    (fun j => M j i) (fun j => hweight j i) (fun j => hM j i))

end
end Schauder.Analyticity
