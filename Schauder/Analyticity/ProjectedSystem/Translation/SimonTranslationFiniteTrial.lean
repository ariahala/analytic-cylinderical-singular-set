import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialBlocks
import Schauder.Geometry.Link.Spectral.LinkFiniteSmoothEigenmodes

/-! # Translation trials built from finite smooth angular expansions -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {R : ℝ}

/-- A finite expansion in smooth high normal sections with smooth base coefficients
gives a smooth trial with exactly the specified low components. Its Sobolev
height at every order is the same finite expansion. -/
theorem exists_simonTranslationTrial_finset {ι : Type*} [Fintype ι]
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (a : Point n → Vec d)
    (b : Point n → linkDegreeOneSubspace A k) (c : ι → Point n → ℝ)
    (u : ι → SmoothNormalSection A)
    (ha : ContDiffOn ℝ ∞ a (cylinder n R)) (hb : ContDiffOn ℝ ∞ b (cylinder n R))
    (hc : ∀ j, ContDiffOn ℝ ∞ (c j) (cylinder n R))
    (hh : ∀ j, is_high_link_section A k (smoothLinkSobolev A hs 0 (u j))) :
    ∃ T : SimonTranslationTrial A hs k n R, T.center = a ∧ T.label = b ∧
      ∀ s p, p ∈ cylinder n R →
        T.sobolevHeight s p = ∑ j, c j p • smoothLinkSobolev A hs s (u j) := by
  classical
  let z (p : Point n) := finsetSmoothNormalSection A Finset.univ (fun j => c j p) u
  let F (p : Point n) : C(Γ,Vec d) := by
    let := A.chartedSpace
    exact ⟨_,(SmoothNormalSection.contMDiff_ambient A (z p)).continuous⟩
  have hF (p : Point n) (θ : Γ) : F p θ = ∑ j, c j p • ((u j).val θ).val :=
    finsetSmoothNormalSection_apply A Finset.univ _ u θ
  let T : SimonTranslationTrial A hs k n R :=
    { center := a, label := b, field := F, heightSection := z,
      smoothCenter := ha, smoothLabel := hb
      smoothFieldChart := by
        intro i
        simp_rw [hF]
        exact ContDiffOn.sum fun j _ =>
          ((hc j).comp contDiff_fst.contDiffOn fun _ (hz : _ ∈ cylinder n R ×ˢ (A.param i).source) => hz.1).smul
            ((contDiffOn_infty.mpr ((u j).property i)).comp contDiff_snd.contDiffOn fun _ (hz : _ ∈ cylinder n R ×ˢ (A.param i).source) => hz.2)
      heightSection_eq := fun _ _ _ => rfl
      high := by
        intro p _
        simp only [is_high_link_section,lowerLinkJet_smoothLinkSobolev]
        apply (simonModel_high_iff_orthogonal A _).mpr
        simp only [z,smoothLinkSobolev_finsetSmoothNormalSection,Submodule.coe_sum,
          Submodule.coe_smul_of_tower]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ <|
          (simonModel_high_iff_orthogonal A _).mp (by
            simpa only [is_high_link_section,lowerLinkJet_smoothLinkSobolev] using hh j) }
  refine ⟨T,rfl,rfl,fun s p hp => ?_⟩
  rw [T.sobolevHeight_eq_smoothLinkSobolev s hp]
  exact smoothLinkSobolev_finsetSmoothNormalSection A hs s Finset.univ (fun j => c j p) u

end
end Schauder.Analyticity
