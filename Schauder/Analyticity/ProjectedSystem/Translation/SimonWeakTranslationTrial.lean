import Schauder.Analyticity.Foundations.SharedAnalysis.ContinuousWeakBaseRepresentative
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialNorm
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical

/-! # The weak mixed-space domain of the translation source -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R : ℝ}

/-- The open base domain on which the distributional derivatives are taken. -/
def cylinderOpens (n : ℕ) (R : ℝ) : Opens (Point n) :=
  ⟨cylinder n R, isOpen_Ioo.prod Metric.isOpen_ball⟩

/-- The continuous representatives of a height and its first two distributional
base derivatives on the positive cylinder. All regularity here is interior,
so even derivatives carrying powers of the radius may be unbounded near zero. -/
def HasContinuousWeakBaseTwoJet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : Point n → E) (R : ℝ) : Prop :=
  ContinuousOn u (cylinder n R) ∧
    ∃ (g : Point n → Point n →L[ℝ] E) (h : Point n → Point n →L[ℝ] Point n →L[ℝ] E),
      TauCeti.HasWeakFDerivOn volume (cylinderOpens n R) u g ∧
      TauCeti.HasWeakFDerivOn volume (cylinderOpens n R) g h ∧
      ContinuousOn g (cylinder n R) ∧ ContinuousOn h (cylinder n R)

/-- Two successive distributional differentiations with continuous representatives
give classical base regularity on the open cylinder. -/
theorem HasContinuousWeakBaseTwoJet.contDiffOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : Point n → E} (hu : HasContinuousWeakBaseTwoJet u R) :
    ContDiffOn ℝ 2 u (cylinder n R) := by
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  obtain ⟨hc,g,h,hg,hh,hgc,hhc⟩ := hu
  have hg₁ : ContDiffOn ℝ 1 g (cylinderOpens n R) :=
    hh.contDiffOn_succ (n := 0) hgc (contDiffOn_zero.mpr hhc)
  exact hg.contDiffOn_succ (n := 1) hc hg₁

/-- On continuous representatives the distributional characterization is equivalent
to classical base regularity. The forward direction identifies the derivatives
used in the cylinder seminorm. -/
theorem hasContinuousWeakBaseTwoJet_iff_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {u : Point n → E} :
    HasContinuousWeakBaseTwoJet u R ↔ ContDiffOn ℝ 2 u (cylinder n R) := by
  refine ⟨HasContinuousWeakBaseTwoJet.contDiffOn, fun h => ?_⟩
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  have hu : ContDiffOn ℝ 1 u (cylinderOpens n R) := h.of_le (by norm_num)
  have hg : ContDiffOn ℝ 1 (fderiv ℝ u) (cylinderOpens n R) :=
    h.fderiv_of_isOpen (cylinderOpens n R).isOpen (by norm_num)
  refine ⟨h.continuousOn, fderiv ℝ u, fderiv ℝ (fderiv ℝ u),
    hu.hasWeakFDerivOn_fderiv, hg.hasWeakFDerivOn_fderiv, hg.continuousOn, ?_⟩
  exact (hg.fderiv_of_isOpen (m := 0) (cylinderOpens n R).isOpen (by norm_num)).continuousOn

/-- An arbitrary distributional representative with continuous first and second
weak derivative fields has a representative in the base-jet carrier. This
also applies to the translation component, whose value has no Hölder term. -/
theorem exists_hasContinuousWeakBaseTwoJet_of_weak_fderiv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : Point n → E}
    {g : Point n → Point n →L[ℝ] E} {h : Point n → Point n →L[ℝ] Point n →L[ℝ] E}
    (hg : TauCeti.HasWeakFDerivOn volume (cylinderOpens n R) u g)
    (hh : TauCeti.HasWeakFDerivOn volume (cylinderOpens n R) g h)
    (hgc : ContinuousOn g (cylinder n R)) (hhc : ContinuousOn h (cylinder n R)) :
    ∃ v : Point n → E, HasContinuousWeakBaseTwoJet v R ∧ u =ᵐ[volume.restrict (cylinder n R)] v := by
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  obtain ⟨v,hvc,he⟩ := exists_continuousOn_ae_eq_of_continuous_weak_fderiv hg hgc
  exact ⟨v,⟨hvc,g,h,hg.congr_ae he,hh,hgc,hhc⟩,he⟩

/-- A representative of a weak mixed-space triple. The open-cylinder angular chart
identities identify the covariant blocks in its mixed seminorm. Finiteness and
smallness of the seminorm are imposed at the requested exponent. -/
structure SimonWeakTranslationTrial (A : LinkAtlas l Γ) (k n s : ℕ) (R : ℝ) where
  height : Point n → LinkSobolev A s
  center : Point n → Vec d
  label : Point n → ↥(linkDegreeOneSubspace A k)
  angularGradient : Point n → LinkTensorSobolev A 1 s
  mixedHessian : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s)
  angularHessian : Point n → LinkTensorSobolev A 2 s
  high : ∀ p ∈ cylinder n R, is_high_link_section A k (height p)
  weakHeight : HasContinuousWeakBaseTwoJet height R
  weakCenter : HasContinuousWeakBaseTwoJet center R
  weakLabel : HasContinuousWeakBaseTwoJet label R
  blocks : ∀ (hs₂ : 2 ≤ s), ∀ p ∈ cylinder n R,
    Schauder.has_cone_angular_blocks A hs₂ height (fun y => y.1⁻¹ • height y) p
      (angularGradient p) (mixedHessian p) (angularHessian p)

namespace SimonWeakTranslationTrial

variable (T S : SimonWeakTranslationTrial A k n s R)

/-- The divided high height at the manuscript angular Sobolev order. -/
def divided (p : Point n) := p.1⁻¹ • T.height p

theorem contDiffOn_height : ContDiffOn ℝ 2 T.height (cylinder n R) := T.weakHeight.contDiffOn

theorem contDiffOn_divided : ContDiffOn ℝ 2 T.divided (cylinder n R) :=
  (contDiff_fst.contDiffOn.inv fun p (hp : p ∈ cylinder n R) => hp.1.1.ne').smul T.contDiffOn_height

theorem contDiffOn_center : ContDiffOn ℝ 2 T.center (cylinder n R) := T.weakCenter.contDiffOn

theorem contDiffOn_label : ContDiffOn ℝ 2 T.label (cylinder n R) := T.weakLabel.contDiffOn

/-- The eight-term mixed seminorm of the chosen weak representative. -/
def mixedSeminorm (α : ℝ≥0) : ℝ≥0∞ :=
  cylMinimalXOn A k α 1 (cylinder n R) T.height T.center T.label
    T.angularGradient T.mixedHessian T.angularHessian

/-- The same seminorm of the actual difference of the heights and their blocks. -/
def mixedDifference (α : ℝ≥0) : ℝ≥0∞ :=
  cylMinimalXOn A k α 1 (cylinder n R) (T.height - S.height) (T.center - S.center)
    (T.label - S.label) (T.angularGradient - S.angularGradient) (T.mixedHessian - S.mixedHessian)
    (T.angularHessian - S.angularHessian)

open private zero_gradient zero_hessian toLp_zero_pair from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialNorm

theorem mixedDifference_self (α : ℝ≥0) : T.mixedDifference T α = 0 := by
  simp [mixedDifference,cylMinimalXOn,cylScaledHolderOn,cylSupOn,rCylGradient,rSqCylHessian,
    zero_gradient,zero_hessian,toLp_zero_pair]

open private angularChartEquations_iff AngularChartEquations.smul_sub
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear

/-- The three angular blocks used in the difference seminorm represent the
covariant derivatives of the difference of the weak height representatives. -/
theorem sub_has_cone_angular_blocks (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s)
    {p : Point n} (hp : p ∈ cylinder n R) :
    let z := T.height - S.height
    Schauder.has_cone_angular_blocks A hs₂ z (fun x => x.1⁻¹ • z x) p
      (T.angularGradient p - S.angularGradient p)
      (T.mixedHessian p - S.mixedHessian p) (T.angularHessian p - S.angularHessian p) := by
  intro z
  have hopen := (cylinderOpens n R).isOpen
  have hd (V : SimonWeakTranslationTrial A k n s R) : DifferentiableAt ℝ V.height p :=
    (V.contDiffOn_height.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
  have hD (e : Point n) : dirDeriv e z p = dirDeriv e T.height p - dirDeriv e S.height p := by
    change fderiv ℝ (T.height - S.height) p e = _
    rw [fderiv_sub (hd T) (hd S)]
    rfl
  apply (angularChartEquations_iff A hs hs₂ z _ p _ _ _).mp
  have h (V : SimonWeakTranslationTrial A k n s R) :=
    (angularChartEquations_iff A hs hs₂ V.height
      (fun x => x.1⁻¹ • V.height x) p _ _ _).mpr (V.blocks hs₂ p hp)
  have hcoords : ((fun j => dirDeriv (coordDir n j) T.height p) -
      fun j => dirDeriv (coordDir n j) S.height p) = fun j =>
      dirDeriv (coordDir n j) T.height p - dirDeriv (coordDir n j) S.height p := by
    funext j
    exact Pi.sub_apply _ _ j
  simpa only [hD,z,Pi.sub_apply,smul_sub,one_smul,hcoords] using
    AngularChartEquations.smul_sub A hs hs₂ (1 : ℝ) (h T) (h S)

end SimonWeakTranslationTrial
end
end Schauder.Analyticity
