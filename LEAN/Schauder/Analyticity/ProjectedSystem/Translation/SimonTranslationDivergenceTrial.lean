import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentityCutoff
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevSmoothCharts
import Schauder.Analyticity.Foundations.MixedWeightedSpaces.PhysicalCoordinateJetNorms

/-! # Canonical angular Sobolev data of off-shell translation trials -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {R : ℝ}

/-- A smooth trial in the translation, degree-one and high modes of the positive cylinder. -/
structure SimonTranslationTrial (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k n : ℕ) (R : ℝ) where
  center : Point n → Vec d
  label : Point n → linkDegreeOneSubspace A k
  field : Point n → C(Γ,Vec d)
  heightSection : Point n → SmoothNormalSection A
  smoothCenter : ContDiffOn ℝ ∞ center (cylinder n R)
  smoothLabel : ContDiffOn ℝ ∞ label (cylinder n R)
  smoothFieldChart : ∀ i, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => field z.1 (A.param i z.2))
    (cylinder n R ×ˢ (A.param i).source)
  heightSection_eq : ∀ p ∈ cylinder n R, ∀ θ, ((heightSection p).val θ).val = field p θ
  high : ∀ p ∈ cylinder n R, is_high_link_section A k (smoothLinkSobolev A hs 0 (heightSection p))

namespace SimonTranslationTrial

variable (T : SimonTranslationTrial A hs k n R)

private theorem cylinder_open : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball

/-- The angular field divided by the physical radius. -/
def divided (p : Point n) : C(Γ,Vec d) := p.1⁻¹ • T.field p

/-- The canonical angular Sobolev section of the divided height. -/
def lift (s : ℕ) := physicalAngularSobolevSection A hs s T.divided

/-- The trial height in angular Sobolev order `s`. -/
def sobolevHeight (s : ℕ) (p : Point n) := p.1 • T.lift s p

/-- Each weighted base derivative of the divided height, realized at angular order `s`. -/
def weightedGradient (s : ℕ) (p : Point n) (j : Fin (n+1)) :=
  physicalAngularSobolevJet A hs s 1 T.divided p (fun _ => coordDir n j)

variable [CompactSpace Γ]

theorem smoothField : ContDiffOn ℝ ∞ T.field (cylinder n R) := by
  apply contDiffOn_infty.mpr
  intro m p hp
  obtain ⟨_,_,_,u,_,_,he⟩ := exists_simonCompactJacobiTest_germ cylinder_open
    T.center T.label T.field T.heightSection T.smoothCenter T.smoothLabel T.smoothFieldChart
    T.heightSection_eq T.high hp
  have hu := contDiff_of_simonTestHeight_chart m u.field u.smoothHeight
  exact (hu.contDiffAt.congr_of_eventuallyEq he.symm).contDiffWithinAt

theorem smooth_divided : ContDiffOn ℝ ∞ T.divided (cylinder n R) :=
  (contDiff_fst.contDiffOn.inv fun p (hp : p ∈ cylinder n R) => hp.1.1.ne').smul T.smoothField

omit [CompactSpace Γ] in
private theorem smooth_divided_chart (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => T.divided z.1 (A.param i z.2))
      (cylinder n R ×ˢ (A.param i).source) :=
  ((contDiff_fst.fst).contDiffOn.inv fun z (hz : z ∈ cylinder n R ×ˢ (A.param i).source) =>
    hz.1.1.1.ne').smul (T.smoothFieldChart i)

omit [CompactSpace Γ] in
private theorem divided_normal (p : Point n) (hp : p ∈ cylinder n R) (θ : Γ) :
    T.divided p θ ∈ sphericalNormalFiber Γ θ := by
  change p.1⁻¹ • T.field p θ ∈ _
  rw [← T.heightSection_eq p hp θ]
  exact (sphericalNormalFiber Γ θ).smul_mem _ ((T.heightSection p).val θ).property

theorem smooth_lift (s : ℕ) : ContDiffOn ℝ ∞ (T.lift s) (cylinder n R) :=
  contDiffOn_physicalAngularSobolevSection_of_jointSmooth hs cylinder_open (fun _ hp => hp.1.1.ne')
    T.smooth_divided T.divided_normal T.smooth_divided_chart s

theorem smooth_sobolevHeight (s : ℕ) : ContDiffOn ℝ ∞ (T.sobolevHeight s) (cylinder n R) :=
  contDiff_fst.contDiffOn.smul (T.smooth_lift s)

theorem smooth_divided_sobolevHeight (s : ℕ) :
    ContDiffOn ℝ ∞ (fun p => p.1⁻¹ • T.sobolevHeight s p) (cylinder n R) :=
  (T.smooth_lift s).congr fun _ hp => inv_smul_smul₀ hp.1.1.ne' _

private theorem realizes (s j : ℕ) :
    (∀ p ∈ cylinder n R, RealizesPhysicalAngularJet A hs s j T.divided p
      (physicalAngularSobolevJet A hs s j T.divided p)) ∧
      ContinuousOn (physicalAngularSobolevJet A hs s j T.divided) (cylinder n R) :=
  (annularChartCover A).realizesContinuousPhysicalAngularJet_of_jointSmooth hs cylinder_open
    T.smooth_divided T.divided_normal T.smooth_divided_chart s j

theorem lower_lift_eq_divided_sobolevHeight {t s : ℕ} (ht : t ≤ s) {p : Point n} (hp : p ∈ cylinder n R) :
    lowerLinkSobolevCLM A ht (T.lift s p) = p.1⁻¹ • T.sobolevHeight t p := by
  change _ = p.1⁻¹ • p.1 • T.lift t p
  rw [inv_smul_smul₀ hp.1.1.ne']
  exact congrArg (fun F : Point n [×0]→L[ℝ] LinkSobolev A t => F 0)
    (((T.realizes s 0).1 p hp).lower_eq ht)

theorem differentiableAt_lower_lift {t s : ℕ} (ht : t ≤ s) {p : Point n} (hp : p ∈ cylinder n R) :
    DifferentiableAt ℝ (fun y => lowerLinkSobolevCLM A ht (T.lift s y)) p :=
  (lowerLinkSobolevCLM A ht).differentiableAt.comp p
    (((T.smooth_lift s).contDiffAt (cylinder_open.mem_nhds hp)).differentiableAt (by simp))

theorem weightedGradient_eq_rCylGradient_lift (s : ℕ) {p : Point n} (hp : p ∈ cylinder n R)
    (j : Fin (n+1)) : T.weightedGradient s p j = rCylGradient (T.lift s) p j := by
  have hd := (contDiffOn_physicalAngularSobolevSection (m := 1)
    cylinder_open (fun _ hy => hy.1.1.ne') T.smooth_divided
    (fun j _ => (T.realizes s j).1) (fun j _ => (T.realizes s j).2)).2 1 le_rfl p hp
  rw [pow_one] at hd
  change physicalAngularSobolevJet A hs s 1 T.divided p _ = _
  rw [← hd, ← physicalCoordinateJetOne_radial_smul]
  rfl

theorem lower_weightedGradient_eq_rCylGradient {t s : ℕ} (ht : t ≤ s) {p : Point n}
    (hp : p ∈ cylinder n R) (j : Fin (n+1)) :
    lowerLinkSobolevCLM A ht (T.weightedGradient s p j) =
      rCylGradient (fun y => y.1⁻¹ • T.sobolevHeight t y) p j := by
  have hlow : lowerLinkSobolevCLM A ht (T.weightedGradient s p j) = T.weightedGradient t p j :=
    congrArg (fun F : Point n [×1]→L[ℝ] LinkSobolev A t => F (fun _ => coordDir n j))
      (((T.realizes s 1).1 p hp).lower_eq ht)
  have he : (fun y : Point n => y.1⁻¹ • T.sobolevHeight t y) =ᶠ[𝓝 p] T.lift t := by
    filter_upwards [cylinder_open.mem_nhds hp] with y hy
    exact inv_smul_smul₀ hy.1.1.ne' _
  rw [hlow, T.weightedGradient_eq_rCylGradient_lift t hp j]
  change p.1 • fderiv ℝ (T.lift t) p _ = p.1 • fderiv ℝ _ p _
  rw [he.fderiv_eq]

/-- The attained Sobolev sections simultaneously represent the divided physical height
and the true weighted coordinate derivatives of that same divided height. -/
theorem exists_representatives (s t : ℕ) {p : Point n} (hp : p ∈ cylinder n R) :
    ∃ (χ : SmoothNormalSection A) (g : Fin (n+1) → SmoothNormalSection A),
      T.lift s p = smoothLinkSobolev A hs s χ ∧
      (∀ j, T.weightedGradient t p j = smoothLinkSobolev A hs t (g j)) ∧
      (∀ θ, (χ.val θ).val = p.1⁻¹ • T.field p θ) ∧
      ∀ j θ, ((g j).val θ).val = p.1 • dirDeriv (coordDir n j) (fun y => y.1⁻¹ • T.field y θ) p := by
  obtain ⟨χ,hχ,hv⟩ := (T.realizes s 0).1 p hp 0
  choose g hg hg' using fun j : Fin (n+1) => (T.realizes t 1).1 p hp (fun _ => coordDir n j)
  refine ⟨χ,g,hv,hg',fun θ => ?_,fun j θ => ?_⟩
  · simpa only [weightedAngularHeightJet_zero,ContinuousMap.zero_apply,sub_zero,divided,ContinuousMap.smul_apply] using hχ θ
  · simpa only [weightedAngularHeightJet,ContinuousMap.zero_apply,sub_zero,pow_one,smul_apply,
      iteratedFDeriv_one_apply,dirDeriv,divided,ContinuousMap.smul_apply] using hg j θ

end SimonTranslationTrial
end
end Schauder.Analyticity
