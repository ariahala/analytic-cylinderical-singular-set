import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceEquation
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceCylinderChart
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceCylinderMoment

/-! # Constant minimal cylinders produce zero translation forcing -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 90000
set_option cleanup.letToHave false

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)}

/-- All tested physical translation coefficients vanish on a translated constant
minimal cylinder. The radial flux is a first moment of the deformed link. -/
theorem HasSimonGaugeModelGeometry.translationCoefficient_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U)
    (D : AnnularChartCover A) (hk : k=l+1) (hl : 0 < l)
    (a : Vec d) (β : linkDegreeOneSubspace A k) (hβ : β ∈ U)
    (u : SmoothNormalSection A) (hu : isMinimalLinkGraph A u) (hvu : v β = u.val)
    (w : Vec d) (c : Fin ((n+1)+1)) (p : Point n) :
    simonPhysicalAmplitudeCoefficient A D v hk (fun _ => a) (fun _ => β) 0 w 0 0 c p = 0 := by
  let B := deformedLinkAtlas A u hu
  let μ (i : Fin A.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param i) x).det
  let ν (i : Fin A.count) (x : Vec l) := Real.sqrt (linkChartMetric (B.param i) x).det
  let J : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l := (β,0,0,0,0,0)
  have hj (i : Fin A.count) (x : Vec l) :
      simonPhysicalFieldJet A (fun _ : Point n => a) (fun _ => β) 0 p i x = J := by
    simp [simonPhysicalFieldJet,J]
    apply ContinuousLinearMap.ext
    intro y
    change p.1⁻¹ • (0 : Vec d) = 0
    exact smul_zero p.1⁻¹
  cases c using Fin.cases with
  | zero =>
    have hz (i : Fin A.count) (x : Vec l) : simonAmplitudeValueJet A
        (0 : linkDegreeOneSubspace A k) (0 : C(Γ,Vec d)) p i x = 0 := by
      simp [simonAmplitudeValueJet]
      apply ContinuousLinearMap.ext
      intro y
      change p.1⁻¹ • (0 : Vec d) = 0
      exact smul_zero p.1⁻¹
    simp only [simonPhysicalAmplitudeCoefficient,simonPhysicalAmplitudeChartCoefficient,
      Fin.cases_zero,hz,map_zero,mul_zero,integral_zero,Finset.sum_const_zero]
  | succ j =>
    let L := simonBaseCoordinate n j
    let m := p.1^(k-1) * L (radialDir n)
    let f (i : Fin A.count) (x : Vec l) := ν i x * ⟪linkDirection u.val (A.param i x),w⟫_ℝ
    have hrow (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
        simonPhysicalAmplitudeChartCoefficient A v hk (fun _ => a) (fun _ => β) 0 w 0 0 j.succ i p x =
          m * f i x := by
      have h := hg.centerPartial_constantCylinder hU hk β hβ u hu hvu i hx (L.smulRight w)
      change μ i x * fderiv ℝ (simonAreaFirstJetDensity A v hk i x) J
        (0,L.smulRight w,0,0,0,0) = ν i x * _ at h
      rw [hvu, ContinuousLinearMap.smulRight_apply, real_inner_smul_right] at h
      simp only [simonPhysicalAmplitudeChartCoefficient,hj,Fin.cases_succ,simonAmplitudeGradientJet,
        ContinuousMap.zero_apply,ContinuousLinearMap.smulRight_zero,smul_zero]
      change p.1^(k-1) * μ i x * _ = m * f i x
      rw [mul_assoc,h]
      dsimp only [m,f]
      ring
    calc
      _ = ∑ i, ∫ x in simonPrecompactAngularCell D i, m * f (D.index i) x := by
        apply Finset.sum_congr rfl
        intro i _
        exact setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i) fun x hx =>
          hrow (D.index i) (closedBall_subset_simonAngularSource D i (simonPrecompactAngularCell_subset_closedBall D i hx))
      _ = m * (∑ i, ∫ x in simonPrecompactAngularCell D i, f (D.index i) x) := by
        simp only [integral_const_mul,Finset.mul_sum]
      _ = 0 := by rw [show (∑ i, ∫ x in simonPrecompactAngularCell D i, f (D.index i) x) = 0
                         from sum_translationMoment_constantMinimalLink D u hu hl w, mul_zero]

/-- The full signed translation source vanishes on every translated cylinder whose
constant label belongs to the normalized minimal-link family. -/
theorem HasSimonGaugeModelGeometry.translationSource_constantCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (D : AnnularChartCover A)
    (chart : NormalizedLinkChart A k) (hk : k=l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (a : Vec d) (β : chart.domain) (hβ : β.val ∈ U) (hv : v β.val = (chart.height β).val) :
    simonTranslationSource A hs D v hk hl hcone (fun _ => a) (fun _ => β.val)
      (0 : Point n → C(Γ,Vec d)) = 0 := by
  funext p
  have hc := hg.translationCoefficient_constantCylinder hU D hk hl a β.val hβ (chart.height β)
    (chart.minimal β) hv
  have hcoef (w : Vec d) (c : Fin ((n+1)+1)) :
      simonPhysicalAmplitudeCoefficient A D v hk (fun _ => a) (fun _ => β.val) 0 w 0 0 c =
        (fun _ => 0) := funext (hc w c)
  have hbal (w : Vec d) : simonPhysicalTestedBalance A D v hk (fun _ => a) (fun _ => β.val) 0 w 0 0 p = 0 := by
    simp [simonPhysicalTestedBalance,hcoef,dirDeriv]
  have hder (e : Point n) : dirDeriv e (fun _ : Point n => a) = fun _ => 0 := by
    funext q
    simp [dirDeriv]
  have hop : translationOp k (fun _ : Point n => a) p = 0 := by
    simp only [translationOp,hder]
    simp [dirDeriv]
  simp [simonTranslationSource,hop,hbal,simonJacobiCurrentVector]

end
end Schauder.Analyticity
