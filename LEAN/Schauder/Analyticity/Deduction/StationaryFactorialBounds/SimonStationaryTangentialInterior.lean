import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCanonical
import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.SimonWeakLowModeUnitTrial
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialBlocks

/-! # Interior smoothness of the canonical physical mixed field -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1800
set_option maxHeartbeats 1800000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

private theorem SimonPhysicalSlice.lower_unitDividedHeight
    (P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) {a b : ℕ} (hab : a ≤ b) {p : Point n} (hp : p ∈ cylinder n 1) :
    lowerLinkSobolevCLM A hab (P.unitDividedSobolevHeight b p) = P.unitDividedSobolevHeight a p := by
  let ρ := τ/16
  let w := spineRescale (0 : Vec n) ρ p
  have hw : w ∈ cylinder n ρ := mapsTo_spineRescale_cylinder 0 (show 0 < ρ by dsimp [ρ]; positivity)
    (by simp) hp
  have hbase : ContDiffOn ℝ ∞ P.dividedHeight (cylinder n ρ) := by
    intro x hx
    exact (contDiffAt_fst.inv hx.1.1.ne').contDiffWithinAt.smul
      ((P.height_smooth.mono (cylinder_subset_simonAnnularBaseBalls hτ)) x hx)
  have hnormal (x : Point n) (hx : x ∈ cylinder n ρ) (θ : Γ) :
      P.dividedHeight x θ ∈ sphericalNormalFiber Γ θ :=
    (P.dividedHeight_normalized ⟨x,hx.1,ball_subset_ball (by dsimp [ρ]; linarith only [hτ]) hx.2⟩).1 θ
  have hchart (i : Fin A.count) := (P.dividedHeight_chart_smooth i).mono
    (prod_mono (cylinder_subset_simonAnnularBaseBalls hτ) (Subset.rfl : (A.param i).source ⊆ _))
  have hjet := ((annularChartCover A).realizesContinuousPhysicalAngularJet_of_jointSmooth hs
    (cylinderOpens n ρ).isOpen hbase hnormal hchart b 0).1 w hw
  have he := congrArg (fun F : Point n [×0]→L[ℝ] LinkSobolev A a => F 0) (hjet.lower_eq hab)
  change lowerLinkSobolevCLM A hab (p.1⁻¹ • ρ⁻¹ • w.1 • physicalAngularSobolevSection A hs b P.dividedHeight w) = _
  rw [map_smul,map_smul,map_smul]
  exact congrArg (fun z : LinkSobolev A a => p.1⁻¹ • ρ⁻¹ • w.1 • z) he

open private angularChartEquations_iff from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear
open private axialMixedCoefficient scalarJetCLM from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionTensor
open private blocks_eq_values from Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCanonical

private theorem smooth_dir {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point n → E}
    (hu : ContDiffOn ℝ ∞ u (cylinder n R)) (e : Point n) :
    ContDiffOn ℝ ∞ (dirDeriv e u) (cylinder n R) :=
  (hu.fderiv_of_isOpen (cylinderOpens n R).isOpen (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem smooth_grad_hess {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point n → E}
    (hu : ContDiffOn ℝ ∞ u (cylinder n R)) :
    ContDiffOn ℝ ∞ (cylGradient u) (cylinder n R) ∧
      ContDiffOn ℝ ∞ (weightedHessian u) (cylinder n R) := by
  refine ⟨(contDiffOn_piLp 2).2 (fun j => smooth_dir hu (coordDir n j)), ?_⟩
  apply (contDiffOn_piLp 2).2
  intro i
  apply (contDiffOn_piLp 2).2
  intro j
  exact contDiff_fst.contDiffOn.smul (smooth_dir (smooth_dir hu (coordDir n j)) (coordDir n i))

/-- All the canonical angular witnesses and the complete mixed argument array of the
physical unit trial are strongly smooth at positive radius, at the fixed Sobolev order. -/
theorem SimonPhysicalSlice.contDiffOn_unitWeakTrial_mixedArguments
    (P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (hs₂ : 2 ≤ s) (T : SimonWeakTranslationTrial A k n s 1)
    (hcan : T.HasCanonicalAngular) (hcenter : T.center = P.unitCenter) (hlabel : T.label = P.unitLabel)
    (hheight : T.height = fun p => (τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) p)) :
    ContDiffOn ℝ ∞ T.mixedArguments (cylinder n 1) := by
  let Ω := cylinder n 1
  let Q (b : ℕ) := P.unitDividedSobolevHeight b
  let Z (b : ℕ) (p : Point n) := p.1 • Q b p
  have hQ (b : ℕ) : ContDiffOn ℝ ∞ (Q b) Ω := P.unitDividedSobolevHeight_contDiffOn_of_physicalSlice hτ b le_rfl
  have hZ (b : ℕ) : ContDiffOn ℝ ∞ (Z b) Ω := contDiff_fst.contDiffOn.smul (hQ b)
  have eqZ (p : Point n) (hp : p ∈ Ω) : T.height p = Z s p := by
    rw [hheight]
    exact (smul_inv_smul₀ hp.1.1.ne' _).symm
  have eqQ : T.divided = Q s := by funext p; simp only [SimonWeakTranslationTrial.divided,hheight]; rfl
  have hz : ContDiffOn ℝ ∞ T.height Ω := (hZ s).congr eqZ
  let L := lowerLinkSobolevCLM A (Nat.le_succ s)
  let G := linkTensorDerivativeCLM A hs 1 s
  let H := linkTensorDerivativeCLM A hs 2 s
  let g (j : Fin (n+1)) (p : Point n) := dirDeriv (coordDir n j) (Z (s+1)) p -
    axialMixedCoefficient j • Q (s+1) p
  let Ut (p : Point n) := G (Q (s+1) p)
  let Mt (p : Point n) := WithLp.toLp 2 fun j => G (g j p)
  let Ht (p : Point n) := H (Q (s+2) p) + metricLinkTensorCLM A hs s (dirDeriv (radialDir n) T.height p)
  have hLow {a b : ℕ} (hab : a ≤ b) {p : Point n} (hp : p ∈ Ω) :
      lowerLinkSobolevCLM A hab (Q b p) = Q a p := P.lower_unitDividedHeight hτ hab hp
  have hD {p : Point n} (hp : p ∈ Ω) (e : Point n) :
      L (dirDeriv e (Z (s+1)) p) = dirDeriv e T.height p := by
    have he : L ∘ Z (s+1) =ᶠ[𝓝 p] T.height := by
      filter_upwards [(cylinderOpens n 1).isOpen.mem_nhds hp] with x hx
      change L (x.1 • Q (s+1) x) = T.height x
      rw [map_smul,hLow (Nat.le_succ s) hx,eqZ x hx]
    have hd := ((hZ (s+1)).contDiffAt ((cylinderOpens n 1).isOpen.mem_nhds hp)).differentiableAt (by simp)
    have hF := he.fderiv_eq (𝕜 := ℝ)
    rw [L.fderiv_comp_left hd] at hF
    exact congrArg (fun l : Point n →L[ℝ] LinkSobolev A s => l e) hF
  have hBlocks (p : Point n) (hp : p ∈ Ω) :
      has_cone_angular_blocks A hs₂ T.height T.divided p (Ut p) (Mt p) (Ht p) := by
    apply (angularChartEquations_iff A hs hs₂ T.height T.divided p _ _ _).mp
    intro i
    refine ⟨fun a => ?_,fun j a => ?_,fun a => ?_⟩
    · apply congrArg
      change linkJetComponent A (Q (s+1) p) 1 (by omega) i a = linkJetComponent A (T.divided p) 1 (by omega) i a
      rw [eqQ,← hLow (Nat.le_succ s) hp]
      rfl
    · apply congrArg
      let J := scalarJetCLM A (show 1 ≤ s by omega) i a
      change J (L (dirDeriv (coordDir n j) (Z (s+1)) p - axialMixedCoefficient j • Q (s+1) p)) =
        J (dirDeriv (coordDir n j) T.height p) - axialMixedCoefficient j • J (T.divided p)
      rw [map_sub,map_smul,hD hp,eqQ,hLow (Nat.le_succ s) hp,map_sub,map_smul]
    · apply congrArg
      change linkJetComponent A (Q (s+2) p) 2 (by omega) i a + _ = linkJetComponent A (T.divided p) 2 hs₂ i a + _
      rw [eqQ,← hLow (Nat.le_add_right s 2) hp]
      rfl
  have hcanEq (p : Point n) (hp : p ∈ Ω) := blocks_eq_values (T.blocks hs₂ p hp) (hBlocks p hp)
  let P₁ := stationaryTensorRep A 1 s
  let P₂ := stationaryTensorRep A 2 s
  have hu : ContDiffOn ℝ ∞ T.angularGradient Ω :=
    (P₁.contDiff.comp_contDiffOn (G.contDiff.comp_contDiffOn (hQ (s+1)))).congr
      fun p hp => (hcan p hp).1.symm.trans (hcanEq p hp).1
  have hm : ContDiffOn ℝ ∞ T.mixedHessian Ω := by
    apply (contDiffOn_piLp 2).2
    intro j
    have hg := (smooth_dir (hZ (s+1)) (coordDir n j)).sub ((hQ (s+1)).const_smul (axialMixedCoefficient j))
    exact (P₁.contDiff.comp_contDiffOn (G.contDiff.comp_contDiffOn hg)).congr
      fun p hp => ((hcan p hp).2.1 j).symm.trans ((hcanEq p hp).2.1 j)
  have hh : ContDiffOn ℝ ∞ T.angularHessian Ω :=
    (P₂.contDiff.comp_contDiffOn ((H.contDiff.comp_contDiffOn (hQ (s+2))).add
      ((metricLinkTensorCLM A hs s).contDiff.comp_contDiffOn (smooth_dir hz (radialDir n))))).congr
      fun p hp => (hcan p hp).2.2.symm.trans (hcanEq p hp).2.2
  have hsub : Ω ⊆ cylinder n (17/16) := prod_mono (Ioo_subset_Ioo le_rfl (by norm_num))
    (ball_subset_ball (by norm_num))
  have hc : ContDiffOn ℝ ∞ P.unitCenter Ω := (P.unitFields_contDiffOn hτ).2.1.mono hsub
  have hl : ContDiffOn ℝ ∞ P.unitLabel Ω := (P.unitFields_contDiffOn hτ).2.2.mono hsub
  rw [← hcenter] at hc
  rw [← hlabel] at hl
  have pair {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
      {u : Point n → E} {w : Point n → F} (hu : ContDiffOn ℝ ∞ u Ω) (hw : ContDiffOn ℝ ∞ w Ω) :
      ContDiffOn ℝ ∞ (fun p => WithLp.toLp 2 (u p,w p)) Ω :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E F).symm.contDiff.comp_contDiffOn (hu.prodMk hw)
  obtain ⟨hgz,hjz⟩ := smooth_grad_hess hz
  obtain ⟨hgc,hjc⟩ := smooth_grad_hess hc
  obtain ⟨hgl,hjl⟩ := smooth_grad_hess hl
  have hd : ContDiffOn ℝ ∞ T.divided Ω := by rw [eqQ]; exact hQ s
  exact ((hd.prodMk (pair hgz hu)).prodMk ((pair hjz (pair hm (pair hm hh))).prodMk hgc)).prodMk
    ((hjc.prodMk hl).prodMk ((contDiff_fst.contDiffOn.smul hgl).prodMk (contDiff_fst.contDiffOn.smul hjl)))

end
end Schauder.Analyticity
