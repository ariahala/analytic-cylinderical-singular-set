import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputsDerivative

/-! # Scalar translation chart jets from the mixed seminorm -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 180000

private def weakTranslationDivided (zH : Point n → LinkSobolev A (s+3))
    (p : Point n) := p.1⁻¹ • zH p

private def weakTranslationGradient (zH : Point n → LinkSobolev A (s+3))
    (p : Point n) (j : Fin (n+1)) :=
  lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega) (rCylGradient (weakTranslationDivided zH) p j)

/-- The normalized first jet and its weighted base derivatives on a common angular
cover. The mixed order is two above the chart order, so the given Sobolev
height itself supplies all the angular derivatives needed for this scalar source. -/
def AnnularChartCover.weakTranslationDivergenceInput (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (zH : Point n → LinkSobolev A (s+3)) (z₀ : Point n → Vec d)
    (z₁ : Point n → ↥(linkDegreeOneSubspace A k)) (p : Point n) :
    SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) ×
      (Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)) :=
  (D.translationDivergenceJetInput hsphere e hm z₀ z₁ (weakTranslationDivided zH)
    (weakTranslationGradient zH) p,
    D.translationDivergenceBaseInput hsphere e hm
      (lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega) ∘ zH) z₀ z₁ (weakTranslationGradient zH) p)

/-- The first chart array is continuously differentiable on the positive cylinder. -/
theorem AnnularChartCover.contDiffOn_weakTranslationDivergenceJetInput
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (zH : Point n → LinkSobolev A (s+3)) (z₀ : Point n → Vec d)
    (z₁ : Point n → ↥(linkDegreeOneSubspace A k)) {R : ℝ}
    (h₀ : ContDiffOn ℝ 2 z₀ (cylinder n R)) (h₁ : ContDiffOn ℝ 2 z₁ (cylinder n R))
    (hq : ContDiffOn ℝ 2 (fun y => y.1⁻¹ • zH y) (cylinder n R)) :
    ContDiffOn ℝ 1 (fun y => (D.weakTranslationDivergenceInput hsphere e hm zH z₀ z₁ y).1)
      (cylinder n R) := by
  let Q := weakTranslationDivided zH
  let G := weakTranslationGradient zH
  let L := lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega)
  let low (y : Point n) := (z₁ y,fderiv ℝ z₀ y,y.1 • fderiv ℝ z₁ y)
  let T := (D.angularFluxInputCLM hsphere k n s e hm).comp
    (lowerSimonFluxSobolevInputCLM A k n s)
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hq₁ : ContDiffOn ℝ 1 Q (cylinder n R) := hq.of_le (by norm_num)
  have hD : ContDiffOn ℝ 1 (fderiv ℝ Q) (cylinder n R) := hq.fderiv_of_isOpen hopen (by norm_num)
  have hG : ContDiffOn ℝ 1 G (cylinder n R) := by
    apply contDiffOn_pi.2
    intro j
    let ev := ContinuousLinearMap.apply ℝ (LinkSobolev A (s+3)) (coordDir n j)
    change ContDiffOn ℝ 1 (fun y => L (y.1 • ev (fderiv ℝ Q y))) (cylinder n R)
    exact L.contDiff.comp_contDiffOn
      (contDiff_fst.contDiffOn.smul (ev.contDiff.comp_contDiffOn hD))
  have hlo : ContDiffOn ℝ 1 low (cylinder n R) :=
    (h₁.of_le (by norm_num)).prodMk ((h₀.fderiv_of_isOpen hopen (by norm_num)).prodMk
      (contDiff_fst.contDiffOn.smul (h₁.fderiv_of_isOpen hopen (by norm_num))))
  exact T.contDiff.comp_contDiffOn (hlo.prodMk (hq₁.prodMk hG))

open private lowerLinkSobolevCLM_lowerLinkSobolevCLM dirDeriv_comp_clm
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputsDerivative

private theorem rCylGradient_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {q : Point n → E} {p : Point n}
    (hq : DifferentiableAt ℝ q p) (j : Fin (n+1)) :
    rCylGradient (L ∘ q) p j = L (rCylGradient q p j) := by
  change p.1 • dirDeriv (coordDir n j) (fun y => L (q y)) p =
    L (p.1 • dirDeriv (coordDir n j) q p)
  rw [dirDeriv_comp_clm L hq, map_smul]

set_option maxHeartbeats 1600000 in
/-- On the positive cylinder the second member of the pair is the actual
radius-weighted derivative of the first, in the common chart Sobolev space. -/
theorem AnnularChartCover.weakTranslationDivergenceInput_derivative
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (zH : Point n → LinkSobolev A (s+3)) (z₀ : Point n → Vec d)
    (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
    {R : ℝ} {p : Point n} (hp : p ∈ cylinder n R)
    (h₀ : ContDiffAt ℝ 2 z₀ p) (h₁ : ContDiffAt ℝ 2 z₁ p)
    (hq : ContDiffOn ℝ 2 (fun y => y.1⁻¹ • zH y) (cylinder n R))
    (a : Fin (n+1)) :
    let Z := D.weakTranslationDivergenceInput hsphere e hm zH z₀ z₁
    DifferentiableAt ℝ (fun y => (Z y).1) p ∧
      (Z p).2 a = p.1 • dirDeriv (coordDir n a) (fun y => (Z y).1) p := by
  intro Z
  let L := lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega)
  let Q := weakTranslationDivided zH
  let G := weakTranslationGradient zH
  have he : (fun y => y.1⁻¹ • (L ∘ zH) y) = L ∘ Q := by
    funext y
    exact (map_smul L y.1⁻¹ (zH y)).symm
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hD (y : Point n) (hy : y ∈ cylinder n R) : DifferentiableAt ℝ Q y :=
    (hq.contDiffAt (hopen.mem_nhds hy)).differentiableAt (by norm_num)
  have hlow : ContDiffOn ℝ 2 (fun y => y.1⁻¹ • (L ∘ zH) y) (cylinder n R) := by
    rw [he]
    exact L.contDiff.comp_contDiffOn hq
  exact D.translationDivergenceBaseInput_eq_weighted_derivative hsphere e hm (L ∘ zH)
    z₀ z₁ Q G hp h₀ h₁ hlow
    (fun y _ => congrFun he.symm y)
    (fun y hy j => by
      rw [he, rCylGradient_comp_clm L (hD y hy)]
      change lowerLinkSobolevCLM A _ (lowerLinkSobolevCLM A _ _) = L _
      exact lowerLinkSobolevCLM_lowerLinkSobolevCLM _ _ _)
    ((lowerLinkSobolevCLM A _).differentiableAt.comp p (hD p hp)) a

end
end Schauder.Analyticity
