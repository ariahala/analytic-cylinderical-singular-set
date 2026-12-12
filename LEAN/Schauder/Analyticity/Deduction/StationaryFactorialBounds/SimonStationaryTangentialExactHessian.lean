import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCoefficientNorm
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialInterior
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceEndpoints
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialWordData
import Schauder.Analyticity.Deduction.SpineTraces.SimonUnitAnalyticTracesFromFactorials

/-! # Factorial control of the prescribed physical angular Hessian -/

namespace Schauder.Analyticity
open Set Metric
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000

variable {d l k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {R : ℝ} {α : ℝ≥0}

local instance exactHessianArgumentsGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance exactHessianArgumentsSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

open private cylHolder_snd_le_of_L2_pair from Schauder.Analyticity.Deduction.SpineTraces.HighModeTraceSobolevRecovery

private theorem radialHolder_le (T : SimonWeakTranslationTrial A k n s R) :
    cylHolder α R (dirDeriv (radialDir n) T.height) ≤ T.mixedSeminorm α := by
  let E := LinkSobolev A s
  let I := Fin (n+1)
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : I => E)) := PiLp.normedSpace 2 ℝ _
  let L : PiLp 2 (fun _ : I => E) →L[ℝ] E := PiLp.proj 2 _ 0
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun x => by
    simpa only [L, PiLp.proj_apply, one_mul] using PiLp.norm_apply_le x 0
  have h := cylHolder_comp_contraction_le L hL α R (cylGradient T.height)
  have hs := cylMinimalXOn_summands_le A k α R (le_refl (T.mixedSeminorm α))
  change cylHolder α R (L ∘ cylGradient T.height) ≤ _
  exact h.trans ((cylHolder_fst_le α R (cylGradient T.height) T.angularGradient).trans hs.2.1)

private theorem mixed_replacing_hessian_le (T : SimonWeakTranslationTrial A k n s R)
    (H : Point n → LinkTensorSobolev A 2 s) :
    cylMinimalXOn A k α 1 (cylinder n R) T.height T.center T.label T.angularGradient T.mixedHessian H ≤
      10*T.mixedSeminorm α + cylHolder α R H := by
  let B := T.mixedSeminorm α
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
    cylMinimalXOn_summands_le A k α R (le_refl (T.mixedSeminorm α))
  let M := T.mixedHessian
  let z := weightedHessian T.height
  let old := T.angularHessian
  have hA := (cylHolder_fst_le α R z _).trans h₃
  have hRest := (cylHolder_snd_le_of_L2_pair α R z _).trans h₃
  have hM := (cylHolder_fst_le α R M (fun p => WithLp.toLp 2 (M p,old p))).trans hRest
  have hInner := (cylHolder_withLp_pair_le α R M H).trans (add_le_add hM le_rfl)
  have hMid := (cylHolder_withLp_pair_le α R M _).trans (add_le_add hM hInner)
  have hOuter := (cylHolder_withLp_pair_le α R z _).trans (add_le_add hA hMid)
  simp only [cylMinimalXOn,cylScaledHolderOn_one_cylinder]
  apply (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add h₁ h₂) hOuter) h₄) h₅) h₆) h₇) h₈).trans_eq
  change B+B+(B+(B+(B+cylHolder α R H)))+B+B+B+B+B = 10*B+cylHolder α R H
  ring

private theorem dividedWord_le (T : SimonWeakTranslationTrial A k n s 1)
    (hT : ContDiffOn ℝ ∞ T.mixedArguments (cylinder n 1)) (hR : R ≤ 1)
    (m : ℕ) (j : Fin m → Fin n) :
    cylHolder α R (cylinderTangentialCoordinateDeriv m j T.divided) ≤ T.tangentialCoefficient α m R := by
  let X := SimonMixedArguments A k n s
  let L : X →L[ℝ] LinkSobolev A s :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.fst ℝ _ _ : X →L[ℝ] _))
  have he : T.divided = L ∘ T.mixedArguments := rfl
  have sub : cylinder n R ⊆ cylinder n 1 :=
    prod_mono (Ioo_subset_Ioo le_rfl hR) (Metric.ball_subset_ball hR)
  have hEq : EqOn (cylinderTangentialCoordinateDeriv m j T.divided)
      (fun p => (cylinderTangentialCoordinateDeriv m j T.mixedArguments p).1.1.1) (cylinder n R) := by
    intro p hp
    change cylinderTangentialCoordinateDeriv m j T.divided p = L (cylinderTangentialCoordinateDeriv m j T.mixedArguments p)
    rw [he,cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv (L.contDiff.comp_contDiffOn hT) m j (sub hp),
      cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv hT m j (sub hp),
      L.iteratedFDeriv_comp_left (hT.contDiffAt ((cylinderOpens n 1).isOpen.mem_nhds (sub hp))) (by simp)]
    rfl
  rw [cylHolder_congr α R hEq]
  apply le_trans ?_ (le_iSup (fun w : Fin m → Fin n =>
    stationaryArgumentsNorm α R (cylinderTangentialCoordinateDeriv m w T.mixedArguments)) j)
  unfold stationaryArgumentsNorm
  exact le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add.trans
    (le_self_add.trans (le_self_add.trans le_self_add)))))

variable [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
  {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε Rbase C₀ : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The higher divided-height slot supplies both additional angular derivatives of the
prescribed physical Hessian. The metric term uses the lower-order radial gradient. -/
theorem SimonPhysicalSlice.hasUnitFactorialMixedBound_of_stationaryTangentialCoefficients
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε Rbase C₀ Cs q)
    (hτ : 0 < τ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hs₂ : 2 ≤ s) (hR : R ≤ 1)
    (T : SimonWeakTranslationTrial A k n s 1) (T₂ : SimonWeakTranslationTrial A k n (s+2) 1)
    (hcenter : T.center = P.unitCenter) (hlabel : T.label = P.unitLabel)
    (hheight : T.height = fun p => (τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) p))
    (hcan₂ : T₂.HasCanonicalAngular) (hcenter₂ : T₂.center = P.unitCenter)
    (hlabel₂ : T₂.label = P.unitLabel)
    (hheight₂ : T₂.height = fun p => (τ/16)⁻¹ • P.sobolevHeight (s+2) (spineRescale 0 (τ/16) p))
    {f : Point n → SimonMixedSourceRange A k s}
    (words : ∀ m j, Nonempty (StationaryTangentialWord T f α m j R))
    {B B₂ L L₂ : ℝ} (hB : 0 ≤ B) (hB₂ : 0 ≤ B₂) (hL : 0 ≤ L) (hL₂ : 0 ≤ L₂)
    (hN : ∀ m, T.tangentialCoefficient α m R ≤ ENNReal.ofReal (B*L^m*(m.factorial:ℝ)))
    (hN₂ : ∀ m, T₂.tangentialCoefficient α m R ≤ ENNReal.ofReal (B₂*L₂^m*(m.factorial:ℝ))) :
    P.HasUnitFactorialMixedBound s α R (((d:ℝ)+10)*(B+B₂)) (max L L₂) := by
  have smooth := P.contDiffOn_unitWeakTrial_mixedArguments hτ (hs₂.trans (Nat.le_add_right s 2))
    T₂ hcan₂ hcenter₂ hlabel₂ hheight₂
  have hQ : T₂.divided = P.unitDividedSobolevHeight (s+2) := by
    funext p
    simp only [SimonWeakTranslationTrial.divided,hheight₂]
    rfl
  have sub : cylinder n R ⊆ cylinder n 1 :=
    prod_mono (Ioo_subset_Ioo le_rfl hR) (Metric.ball_subset_ball hR)
  intro m j
  let W := (words m j).some
  let V := W.trial
  let ρ := τ/16
  let S := spineRescale (0 : Vec n) ρ
  let Z := fun p => ρ⁻¹ • P.sobolevHeight s (S p)
  let Qm := cylinderTangentialCoordinateDeriv m j (P.unitDividedSobolevHeight (s+2))
  let Hm := cylinderTangentialCoordinateDeriv m j
    (canonicalHighAngularHessian A hsphere (fun p => p.1⁻¹ • P.sobolevHeight s p)
      (fun p => physicalCoordinateJetZero n _ (physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight p))
      (fun p => physicalCoordinateJetOne n _ (physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight p)) ∘ S)
  have hz : V.height = cylinderTangentialCoordinateDeriv m j Z := W.height_eq.trans (congrArg _ hheight)
  have hc : V.center = cylinderTangentialCoordinateDeriv m j P.unitCenter := W.center_eq.trans (congrArg _ hcenter)
  have hl : V.label = cylinderTangentialCoordinateDeriv m j P.unitLabel := W.label_eq.trans (congrArg _ hlabel)
  let b₁ := ENNReal.ofReal (B*L^m*(m.factorial:ℝ))
  let b₂ := ENNReal.ofReal (B₂*L₂^m*(m.factorial:ℝ))
  have hx : V.mixedSeminorm α ≤ b₁ := by
    apply W.norm_eq.le.trans
    exact (le_iSup (fun w : Fin m → Fin n => stationaryArgumentsNorm α R
      (cylinderTangentialCoordinateDeriv m w T.mixedArguments)) j).trans (hN m)
  have hq : cylHolder α R Qm ≤ b₂ := by
    change cylHolder α R (cylinderTangentialCoordinateDeriv m j (P.unitDividedSobolevHeight (s+2))) ≤ _
    rw [← hQ]
    exact (dividedWord_le T₂ smooth hR m j).trans (hN₂ m)
  let G := linkTensorDerivativeCLM A hsphere 2 s
  let g := metricLinkTensorCLM A hsphere s
  let z' := dirDeriv (radialDir n) V.height
  have eqH : EqOn Hm ((G ∘ Qm) + (g ∘ z')) (cylinder n R) := by
    intro p hp
    change Hm p = G (Qm p) + g (dirDeriv (radialDir n) V.height p)
    rw [hz]
    exact (P.canonicalHighAngularHessian_unitDivided_tangential_eq hτ s hχ m j p (sub hp)).2
  have hH : cylHolder α R Hm ≤ b₂ + (d:ℝ≥0∞)*b₁ := by
    rw [cylHolder_congr α R eqH]
    apply (cylHolder_add_le α R _ _).trans
    apply add_le_add ((cylHolder_comp_contraction_le G (norm_linkTensorDerivativeCLM_le A hsphere 2 s) α R Qm).trans hq)
    have h := cylHolder_comp_clm_le g (B := (d:ℝ≥0)) (by exact_mod_cast norm_metricLinkTensorCLM_le A hsphere s) α R z'
    exact h.trans (mul_le_mul_right (le_trans (radialHolder_le V) hx) _)
  refine ⟨V.angularGradient,V.mixedHessian,?_⟩
  change cylMinimalXOn A k α 1 (cylinder n R) (cylinderTangentialCoordinateDeriv m j Z)
    (cylinderTangentialCoordinateDeriv m j P.unitCenter) (cylinderTangentialCoordinateDeriv m j P.unitLabel)
    V.angularGradient V.mixedHessian Hm ≤ _
  rw [← hz,← hc,← hl]
  apply (mixed_replacing_hessian_le V Hm).trans
  apply (add_le_add (mul_le_mul_right hx (10:ℝ≥0∞)) hH).trans
  let F := (max L L₂)^m*(m.factorial:ℝ)
  have hF : 0 ≤ F := mul_nonneg (pow_nonneg (hL.trans (le_max_left _ _)) _) (Nat.cast_nonneg _)
  have lt₁ : B*L^m*(m.factorial:ℝ) ≤ B*F := by
    dsimp [F]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL (le_max_left _ _) m) hB) (Nat.cast_nonneg _)
  have lt₂ : B₂*L₂^m*(m.factorial:ℝ) ≤ B₂*F := by
    dsimp [F]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hL₂ (le_max_right _ _) m) hB₂) (Nat.cast_nonneg _)
  have hb₁ : b₁ ≤ ENNReal.ofReal (B*F) := ENNReal.ofReal_le_ofReal lt₁
  have hb₂ : b₂ ≤ ENNReal.ofReal (B₂*F) := ENNReal.ofReal_le_ofReal lt₂
  apply (add_le_add (mul_le_mul_right hb₁ (10:ℝ≥0∞))
    (add_le_add hb₂ (mul_le_mul_right hb₁ (d:ℝ≥0∞)))).trans
  have num : (10:ℝ≥0∞) = ENNReal.ofReal 10 := by norm_num
  have dim : (d:ℝ≥0∞) = ENNReal.ofReal (d:ℝ) := by simp
  rw [num,dim,← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_mul (Nat.cast_nonneg d),
    ← ENNReal.ofReal_add (mul_nonneg hB₂ hF) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 10*(B*F)+(B₂*F+(d:ℝ)*(B*F)) ≤ ((d:ℝ)+10)*(B+B₂)*(max L L₂)^m*(m.factorial:ℝ)
  rw [mul_assoc (((d:ℝ)+10)*(B+B₂))]
  change _ ≤ ((d:ℝ)+10)*(B+B₂)*F
  nlinarith only [mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hB₂ hF),mul_nonneg hB₂ hF]

end
end Schauder.Analyticity
