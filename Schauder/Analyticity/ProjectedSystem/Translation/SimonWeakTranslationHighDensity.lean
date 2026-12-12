import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevProjection
import Schauder.Geometry.Link.Spectral.LinkHighSobolevProjection

/-! # Smooth approximation of the finite high-mode jets in the translation source -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private exists_smooth_of_mem_modelLowSpace from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiHighRange
open private jet_addScaledSection from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex
open private dirDeriv_comp_clm_eqOn from Schauder.Geometry.Link.Spectral.LinkHighSobolevProjection

/-- Every high Sobolev section is a strong limit, at the same Sobolev order, of
smooth sections orthogonal to the translation and degree-one modes. -/
theorem exists_tendsto_smooth_high (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    {z : LinkSobolev A s} (hz : is_high_link_section A k z) :
    ∃ v : ℕ → SmoothNormalSection A,
      (∀ i, is_high_link_section A k (smoothLinkSobolev A hs 0 (v i))) ∧
      Tendsto (fun i => smoothLinkSobolev A hs s (v i)) atTop (𝓝 z) := by
  classical
  obtain ⟨P,hP,hh,hfix,-⟩ := exists_linkHighSobolevPhysicalProjection (n := 0) A hs k s
  let S := simonModelLowSpace A k
  let : CompleteSpace S := (isClosed_closure : IsClosed (S : Set (LinkJetL2 A 0))).completeSpace_coe
  have hsm (u : SmoothNormalSection A) : ∃ v : SmoothNormalSection A,
      smoothLinkSobolev A hs s v = P (smoothLinkSobolev A hs s u) := by
    let z₀ := (smoothLinkSobolev A hs 0 u).val
    obtain ⟨η,hη⟩ := exists_smooth_of_mem_modelLowSpace (hs := hs) (S.starProjection z₀)
      (S.starProjection_apply_mem z₀)
    let v := simonTestHeightCombination A u η (-1)
    refine ⟨v,lowerLinkSobolevCLM_injective A hs (Nat.zero_le s) ?_⟩
    apply Subtype.ext
    simp only [lowerLinkSobolevCLM_val,hP,lowerLinkJet_smoothLinkSobolev]
    change (smoothLinkSobolev A hs 0 v).val = z₀ - S.starProjection z₀
    simp only [v,simonTestHeightCombination,jet_addScaledSection,hη,neg_one_smul,sub_eq_add_neg,z₀]
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_smoothLinkSobolev A hs s z)
  choose u hu using hx
  choose v hv using fun i => hsm (u i)
  refine ⟨v,fun i => ?_,?_⟩
  · have h := hh (smoothLinkSobolev A hs s (u i))
    rw [← hv i] at h
    simpa only [is_high_link_section,lowerLinkJet_smoothLinkSobolev] using h
  · simpa only [hv,hu,hfix z hz,Function.comp_def] using P.continuous.continuousAt.tendsto.comp hlim

/-- A single sequence approximates every member of a tuple at the same order,
preserving the high projection exactly at each stage. -/
theorem exists_tendsto_smooth_high_family {ι : Type*} (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (z : ι → LinkSobolev A s) (hz : ∀ j, is_high_link_section A k (z j)) :
    ∃ v : ℕ → ι → SmoothNormalSection A,
      (∀ i j, is_high_link_section A k (smoothLinkSobolev A hs 0 (v i j))) ∧
      Tendsto (fun i j => smoothLinkSobolev A hs s (v i j)) atTop (𝓝 z) := by
  choose v hh hv using fun j => exists_tendsto_smooth_high hs (hz j)
  exact ⟨fun i j => v j i,fun i j => hh j i,tendsto_pi_nhds.mpr hv⟩

/-- First and second base derivative coefficients of a high field remain high
at each point of its open base domain. -/
theorem high_base_jets_of_high (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set (Point n)} (hU : IsOpen U) {z : Point n → LinkSobolev A s}
    (h : ∀ p ∈ U, is_high_link_section A k (z p)) (hd : ContDiffOn ℝ 2 z U)
    {p : Point n} (hp : p ∈ U) :
    (∀ v, is_high_link_section A k (dirDeriv v z p)) ∧
      ∀ v w, is_high_link_section A k (dirDeriv v (dirDeriv w z) p) := by
  obtain ⟨P,-,hh,hfix,-⟩ := exists_linkHighSobolevPhysicalProjection (n := n) A hs k s
  obtain ⟨h₁,h₂⟩ := dirDeriv_comp_clm_eqOn (ContinuousLinearMap.id ℝ _) P hU
    (fun x hx => hfix _ (h x hx)) hd hp
  exact ⟨fun v => h₁ v ▸ hh _, fun v w => h₂ v w ▸ hh _⟩

end
end Schauder.Analyticity
