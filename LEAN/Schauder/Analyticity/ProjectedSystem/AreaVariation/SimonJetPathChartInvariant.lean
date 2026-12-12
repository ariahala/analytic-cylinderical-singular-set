import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaDensityChartInvariant
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonJetColumnFrechet

/-! # Finite independent column variations are angular chart invariant -/

namespace Schauder.Analyticity

open Metric Set
open private SimonPhysicalSlice.translationJetDensityPath_one_eq_rawAffine
  from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonJetColumnFrechet

set_option cleanup.letToHave false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 900000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

private theorem translationJetDensityPath_eq_one_smul
    (hk : k = l+1) (p : Point n) (i : Fin A.count) (x : Vec l) (j : Fin (n+1)) (w : Vec d) (s : ℝ) :
    P.translationJetDensityPath hk i j p x w s = P.translationJetDensityPath hk i j p x (s • w) 1 := by
  have h : s • (simonBaseCoordinate n j).smulRight w = (simonBaseCoordinate n j).smulRight (s • w) := by
    exact ((ContinuousLinearMap.smulRightL ℝ (Point n) (Vec d) (simonBaseCoordinate n j)).map_smul s w).symm
  unfold SimonPhysicalSlice.translationJetDensityPath
  rw [one_smul,h]

/-- The whole path in an arbitrary independent center-gradient column
gives the same normalized Gram density in both angular charts. -/
theorem translationJetDensityPath_eq_of_overlap (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : (P.gauge p.val).2 ∈ U)
    (w : Vec d) (b : Fin (n+1)) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    P.translationJetDensityPath hk i b p.val x w = P.translationJetDensityPath hk j b p.val y w := by
  funext s
  let H := fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x
  let W := simonTranslationFrameVariation hk (s • w) b
  let T := simonEuclideanChartCoords n hk
  have hW : W.comp (simonAngularFrameChange n hk H) = W := by
    ext u : 1
    change simonBaseCoordinate n b (T (simonAngularFrameChange n hk H u)).1 • (splitCoords d n).symm (s • w,0) =
      simonBaseCoordinate n b (T u).1 • (splitCoords d n).symm (s • w,0)
    rw [show T (simonAngularFrameChange n hk H u) = _ from simonEuclideanChartCoords_frameChange hk H u]
  have hsum : fderiv ℝ (P.euclideanLinkChart hk i) (T.symm (p.val,x)) + W =
      (fderiv ℝ (P.euclideanLinkChart hk j) (T.symm (p.val,y)) + W).comp (simonAngularFrameChange n hk H) := by
    rw [ContinuousLinearMap.add_comp,hW]
    exact congrArg (· + W) (E.fderiv_euclideanLinkChart_transition hk p hx hy he)
  have hm := chartDensity_eq_mul_transitionDet A hx hy he
  have ht : ‖H.toLinearMap.det‖ ≠ 0 := by
    intro h; rw [show ‖(fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x).toLinearMap.det‖ = 0 from h,mul_zero] at hm
    exact (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne' hm
  rw [translationJetDensityPath_eq_one_smul hk p.val i x b w s, translationJetDensityPath_eq_one_smul hk p.val j y b w s,
    SimonPhysicalSlice.translationJetDensityPath_one_eq_rawAffine P hk i b hU hg p.property hx hb,
    SimonPhysicalSlice.translationJetDensityPath_one_eq_rawAffine P hk j b hU hg p.property hy hb,
    hsum, regularChartJacobian_comp_source, det_simonAngularFrameChange, hm, ← mul_assoc, mul_div_mul_right _ _ ht]

/-- The same finite-variation invariance holds when only the independent
scaled label-gradient column is changed. -/
theorem labelJetDensityPath_eq_of_overlap (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p : SimonAnnularCenter n τ) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : (P.gauge p.val).2 ∈ U)
    (u : ↥(linkDegreeOneSubspace A k)) (b : Fin (n+1)) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y) :
    P.labelJetDensityPath hk i b p.val x u = P.labelJetDensityPath hk j b p.val y u := by
  rw [P.labelJetDensityPath_eq_translationJetDensityPath, P.labelJetDensityPath_eq_translationJetDensityPath, he]
  exact E.translationJetDensityPath_eq_of_overlap hk p hU hg hb _ b hx hy he

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
