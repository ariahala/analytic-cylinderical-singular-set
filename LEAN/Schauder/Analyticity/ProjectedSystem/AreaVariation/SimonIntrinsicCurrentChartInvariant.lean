import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonShapeDensityChartInvariant
import Schauder.Analyticity.ProjectedSystem.Translation.SimonIntrinsicTranslationEquation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonLabelJetDensity

/-! # Independent center and label-gradient derivatives on angular overlaps -/

namespace Schauder.Analyticity

set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

open Filter Metric Set MeasureTheory
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

private theorem injective_fderiv_linkChart_at (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i) ((simonEuclideanChartCoords n hk).symm (p.val,x))) := by
  apply (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) _).2
  change (simonEuclideanChartCoords n hk) ((simonEuclideanChartCoords n hk).symm (p.val,x)) ∈
    (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
  rw [ContinuousLinearEquiv.apply_symm_apply]; exact ⟨p.property,hx⟩

/-- The independent center-gradient derivative of the intrinsic area density
has the same value in every chart representing the link point. -/
theorem deriv_translationJetDensityPath_eq (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : (P.gauge p.val).2 ∈ U)
    (w : Vec d) (b : Fin (n+1)) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    deriv (P.translationJetDensityPath hk i b p.val x w) 0 = deriv (P.translationJetDensityPath hk j b p.val y w) 0 := by
  let W := fun (_ : Point n) (_ : Γ) => (splitCoords d n).symm (w,0)
  have h := E.shapeCoefficient_div_chartDensity_eq hk W p hx hy he (differentiableAt_const _) b.succ
  change P.translationCellFlux hk w i b (p.val,x) / _ = P.translationCellFlux hk w j b (p.val,y) / _ at h
  rw [(P.hasDerivAt_translationJetDensityPath hk i b hU hm p.property hx hb (E.injective_fderiv_linkChart_at hk p i hx) w).deriv,
      (P.hasDerivAt_translationJetDensityPath hk j b hU hm p.property hy hb (E.injective_fderiv_linkChart_at hk p j hy) w).deriv,
      mul_comm (p.val.1 ^ l), ← div_div, mul_comm (p.val.1 ^ l), ← div_div, h]

/-- The independent scaled label-gradient derivative transforms in the same
way. Its translation direction is the actual displacement of the link. -/
theorem deriv_labelJetDensityPath_eq (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : (P.gauge p.val).2 ∈ U)
    (u : ↥(linkDegreeOneSubspace A k)) (b : Fin (n+1)) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    deriv (P.labelJetDensityPath hk i b p.val x u) 0 = deriv (P.labelJetDensityPath hk j b p.val y u) 0 := by
  rw [P.labelJetDensityPath_eq_translationJetDensityPath, P.labelJetDensityPath_eq_translationJetDensityPath, he]
  exact E.deriv_translationJetDensityPath_eq hk p hU hm hb _ b hx hy he

/-- The intrinsic angular translation integrand evaluates in any parent
chart, independently of the cover used to form the integral. -/
theorem intrinsicTranslationDensity_param_of_mem_source (E : P.EmbeddedRegularSlice D smallness distortion)
    (D' : AnnularChartCover A) (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : (P.gauge p.val).2 ∈ U)
    (w : Vec d) (b : Fin (n+1)) {i : Fin A.count} {x : Vec l} (hx : x ∈ (A.param i).source) :
    simonPrecompactAngularFunction D' (fun a y => deriv (P.translationJetDensityPath hk (D'.index a) b p.val y w) 0) (A.param i x) =
      deriv (P.translationJetDensityPath hk i b p.val x w) 0 :=
  simonPrecompactAngularFunction_param_of_compatible D' _
    (fun _ _ _ _ ha hb' h => E.deriv_translationJetDensityPath_eq hk p hU hm hb w b ha hb' h) hx

/-- Two different precompact partitions give the same signed current. -/
theorem intrinsicTranslationCurrent_eq_of_cover (E : P.EmbeddedRegularSlice D smallness distortion)
    (D' D'' : AnnularChartCover A) (hk : k = l+1) (p : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : (P.gauge p.val).2 ∈ U) (w : Vec d) (b : Fin (n+1)) :
    P.intrinsicTranslationCurrent D' hk w b p.val = P.intrinsicTranslationCurrent D'' hk w b p.val := by
  apply integral_congr_ae
  apply Eventually.of_forall
  intro θ
  obtain ⟨i,hi⟩ := A.covers θ
  have hx := (A.param i).map_target hi
  have h := (E.intrinsicTranslationDensity_param_of_mem_source D' hk p hU hm hb w b hx).trans
    (E.intrinsicTranslationDensity_param_of_mem_source D'' hk p hU hm hb w b hx).symm
  rwa [(A.param i).right_inv hi] at h

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
