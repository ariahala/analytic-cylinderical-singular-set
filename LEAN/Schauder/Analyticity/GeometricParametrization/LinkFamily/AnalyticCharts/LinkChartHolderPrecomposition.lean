import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkChartHolderComposition

/-! # Local Hölder regularity under smooth coordinate changes -/

namespace Schauder.Analyticity

open Filter Set
open scoped NNReal ContDiff Topology

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Precomposing a local Hölder jet with a coordinate change that has one
more continuous derivative preserves the full Hölder exponent. -/
theorem HasLocalHolderJet.comp_of_contDiffOn_succ {U : Set E} {V : Set F}
    (hU : IsOpen U) (hV : IsOpen V) {β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β ≤ 1) (n : ℕ)
    {f : E → F} (hmap : MapsTo f U V) :
    ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : F → G},
      HasLocalHolderJet β n V g → ContDiffOn ℝ (n + 1 : ℕ) f U →
        HasLocalHolderJet β n U (g ∘ f) := by
  induction n with
  | zero =>
    intro G _ _ g hg hf
    have hfc : ContDiffOn ℝ 0 f U := hf.of_le (by simp)
    refine ⟨hg.1.comp hfc hmap, fun K hKU hK => ?_⟩
    have hKV : f '' K ⊆ V := MapsTo.image_subset (fun p hp => hmap (hKU hp))
    obtain ⟨L, hL⟩ := (HasLocalHolderJet.of_succ (β := 1) hf hU le_rfl).2 K hKU hK
    obtain ⟨B, hB⟩ := hg.2 (f '' K) hKV (hK.image_of_continuousOn (hfc.continuousOn.mono hKU))
    have hc := (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mp hB).comp
      (TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mp hL) (mapsTo_image f K)
    exact ⟨_, TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mpr (by simpa only [mul_one] using hc)⟩
  | succ n ih =>
    intro G _ _ g hg hf
    have hf' : ContDiffOn ℝ (n + 1 : ℕ) f U := hf.of_le (by exact_mod_cast (n + 1).le_succ)
    have hdiag : HasLocalHolderJet β n U (_root_.fderiv ℝ g ∘ f) := ih (hg.fderiv hV) hf'
    have hfD : ContDiffOn ℝ (n + 1 : ℕ) (_root_.fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
    have hpair := hdiag.prodMk (HasLocalHolderJet.of_succ hfD hU hβ₁) hU
    let comp : ((F →L[ℝ] G) × (E →L[ℝ] F)) → (E →L[ℝ] G) := fun x => x.1.comp x.2
    have hc : ContDiff ℝ ∞ comp := contDiff_fst.clm_comp contDiff_snd
    have hc' := hpair.comp_smooth (g := comp) hU hβ hβ₁ (fun _ _ => hc.contDiffAt)
    have hd : HasLocalHolderJet β n U (_root_.fderiv ℝ (g ∘ f)) := by
      apply hc'.congr hU
      intro p hp
      have hdg := (hg.1.contDiffAt (hV.mem_nhds (hmap hp))).differentiableAt
        (by exact_mod_cast n.succ_ne_zero)
      have hdf := (hf'.contDiffAt (hU.mem_nhds hp)).differentiableAt
        (by exact_mod_cast n.succ_ne_zero)
      exact (hdg.hasFDerivAt.comp p hdf.hasFDerivAt).fderiv.symm
    refine ⟨hg.1.comp hf' hmap, fun K hKU hK => ?_⟩
    obtain ⟨B, hB⟩ := hd.2 K hKU hK
    exact ⟨B, TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mpr hB⟩

end

end Schauder.Analyticity
