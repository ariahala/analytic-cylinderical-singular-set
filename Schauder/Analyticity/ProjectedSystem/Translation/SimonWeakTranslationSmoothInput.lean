import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputCore
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceRealization

/-! # Agreement of the weak and smooth translation chart inputs -/

namespace Schauder.Analyticity.SimonTranslationTrial

open Filter Module Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  [CompactSpace Γ] {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {R : ℝ}

open private weakTranslationDivided weakTranslationGradient
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputCore

private theorem rCylGradient_eq_of_eventuallyEq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : Point n → E} {p : Point n}
    (h : u =ᶠ[𝓝 p] v) (j : Fin (n+1)) : rCylGradient u p j = rCylGradient v p j := by
  change p.1 • fderiv ℝ u p (coordDir n j) = p.1 • fderiv ℝ v p (coordDir n j)
  rw [h.fderiv_eq]

set_option maxHeartbeats 1600000 in
/-- The chart data of a canonical smooth trial agree with the data built from
its height at the full mixed order. -/
theorem weakTranslationDivergenceInput_eq
    (T : SimonTranslationTrial A hs k n R) (D : AnnularChartCover A)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : Module.finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    {p : Point n} (hp : p ∈ cylinder n R) :
    D.weakTranslationDivergenceInput hs e hm (T.sobolevHeight (s+3)) T.center T.label p =
      (T.jetInput D e hm p,T.baseInput D e hm p) := by
  let Z := D.weakTranslationDivergenceInput hs e hm (T.sobolevHeight (s+3)) T.center T.label
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hQ (t : ℕ) : EqOn (fun y => y.1⁻¹ • T.sobolevHeight t y) (T.lift t) (cylinder n R) :=
    fun y hy => inv_smul_smul₀ hy.1.1.ne' _
  have hjet : EqOn (fun y => (Z y).1) (T.jetInput D e hm) (cylinder n R) := by
    intro y hy
    have hnear : ∀ᶠ t in 𝓝 y, t ∈ cylinder n R := hopen.mem_nhds hy
    have hG (j : Fin (n+1)) :
        weakTranslationGradient (T.sobolevHeight (s+3)) y j = T.weightedGradient (s+2) y j := by
      change lowerLinkSobolevCLM A _
        (rCylGradient (fun t => t.1⁻¹ • T.sobolevHeight (s+3) t) y j) = _
      rw [rCylGradient_eq_of_eventuallyEq (hnear.mono fun t ht => hQ (s+3) ht) j,
        ← T.weightedGradient_eq_rCylGradient_lift (s+3) hy j,
        T.lower_weightedGradient_eq_rCylGradient (show s+2 ≤ s+3 by omega) hy j,
        rCylGradient_eq_of_eventuallyEq (hnear.mono fun t ht => hQ (s+2) ht) j,
        ← T.weightedGradient_eq_rCylGradient_lift (s+2) hy j]
    change D.translationDivergenceJetInput hs e hm T.center T.label
      (weakTranslationDivided (T.sobolevHeight (s+3)))
      (weakTranslationGradient (T.sobolevHeight (s+3))) y = _
    unfold jetInput AnnularChartCover.translationDivergenceJetInput
    rw [show weakTranslationDivided (T.sobolevHeight (s+3)) y = T.lift (s+3) y from hQ _ hy,
      funext hG]
  refine Prod.ext (hjet hp) ?_
  funext j
  have hd := D.weakTranslationDivergenceInput_derivative hs e hm (T.sobolevHeight (s+3))
    T.center T.label hp ((T.smoothCenter.contDiffAt (hopen.mem_nhds hp)).of_le (by simp))
    ((T.smoothLabel.contDiffAt (hopen.mem_nhds hp)).of_le (by simp))
    ((T.smooth_divided_sobolevHeight (s+3)).of_le (by simp)) j
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ cylinder n R := hopen.mem_nhds hp
  have he : (fun y => (Z y).1) =ᶠ[𝓝 p] T.jetInput D e hm := hnear.mono fun _ hy => hjet hy
  change (Z p).2 j = T.baseInput D e hm p j
  calc
    _ = p.1 • dirDeriv (coordDir n j) (fun y => (Z y).1) p := hd.2
    _ = p.1 • dirDeriv (coordDir n j) (T.jetInput D e hm) p := by
      simp only [dirDeriv, he.fderiv_eq]
    _ = _ := (T.jetInput_derivative D e hm hp j).2.symm

end
end Schauder.Analyticity.SimonTranslationTrial
