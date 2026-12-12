import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAreaCells
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonChartCoordinateVolume
import Schauder.Analyticity.ProjectedSystem.AreaVariation.AngularCurrentFubini

/-! # The flux and source of a base-dependent geometrical variation -/

namespace Schauder.Analyticity

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}



open private smulRight_comp_eq_sum_baseCoordinate from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTest
open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

set_option maxHeartbeats 850000
set_option cleanup.letToHave false

/-- The value and all first derivatives of a scalar base test. Index zero
carries the source and the successors carry the radial and spine fluxes. -/
noncomputable def simonBaseTestJet (φ : Point n → ℝ) (a : Fin ((n+1)+1)) (p : Point n) : ℝ :=
  Fin.cases (φ p) (fun j => dirDeriv (coordDir n j) φ p) a

/-- The frame variation paired with a base test or one of its derivatives.
The source includes spatial and angular derivatives of the moving field. -/
noncomputable def simonShapeFrameVariation (hk : k = l+1) (W : Vec (k+n) → Vec (d+n))
    (a : Fin ((n+1)+1)) (z : Vec (k+n)) : Vec (k+n) →L[ℝ] Vec (d+n) :=
  let T := simonEuclideanChartCoords n hk
  let π := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  Fin.cases (fderiv ℝ W z) (fun j => ((simonBaseCoordinate n j).comp π).smulRight (W z)) a

/-- Product rule for a variation by a scalar base test times a moving field. -/
theorem fderiv_simonBaseTest_smul (hk : k = l+1) (W : Vec (k+n) → Vec (d+n))
    (φ : Point n → ℝ) (z : Vec (k+n))
    (hφ : DifferentiableAt ℝ φ (simonEuclideanChartCoords n hk z).1) (hW : DifferentiableAt ℝ W z) :
    fderiv ℝ (fun x => φ (simonEuclideanChartCoords n hk x).1 • W x) z =
      ∑ a, simonBaseTestJet φ a (simonEuclideanChartCoords n hk z).1 • simonShapeFrameVariation hk W a z := by
  let T := simonEuclideanChartCoords n hk
  let π : Vec (k+n) →L[ℝ] Point n :=
    (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  have hd := ((hφ.hasFDerivAt.comp z π.hasFDerivAt).smul hW.hasFDerivAt).fderiv
  rw [Fin.sum_univ_succ]
  exact hd.trans (congrArg (fun L => φ (π z) • fderiv ℝ W z + L)
    (smulRight_comp_eq_sum_baseCoordinate π (W z) (fderiv ℝ φ (π z))))

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The local scalar coefficient of the first variation in a prescribed
physical direction. It uses the differential of the actual physical chart. -/
noncomputable def shapeCoefficient (hk : k = l+1) (W : Point n → Γ → Vec (d+n))
    (i : Fin A.count) (a : Fin ((n+1)+1)) (u : Point n × Vec l) : ℝ :=
  let z := (simonEuclideanChartCoords n hk).symm u
  fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z)
    (simonShapeFrameVariation hk (simonEuclideanVelocity A hk i W) a z)

/-- The angular integral of the source (index zero) or weighted radial/spine
flux (successor index), computed on a finite precompact angular cover. -/
noncomputable def weightedShapeCoefficient (D : AnnularChartCover A) (hk : k = l+1)
    (W : Point n → Γ → Vec (d+n)) (a : Fin ((n+1)+1)) (p : Point n) : ℝ :=
  ∑ i, ∫ x in (momentCoverAtlas D).integrationCell i, P.shapeCoefficient hk W (D.index i) a (p,x)

theorem contDiffOn_shapeCoefficient (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (W : Point n → Γ → Vec (d+n))
    (i : Fin A.count) (hW : ContDiffOn ℝ ∞ (fun u : Point n × Vec l => W u.1 (A.param i u.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (a : Fin ((n+1)+1)) : ContDiffOn ℝ ∞ (P.shapeCoefficient hk W i a)
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source) := by
  let T := simonEuclideanChartCoords n hk
  let f := P.euclideanLinkChart hk i
  let G := simonEuclideanVelocity A hk i W
  let Ω := simonEuclideanChartSource A n τ hk i
  obtain ⟨_,ho,_,_,hf,hr⟩ := E.euclideanSupportChart_properties hk p₀ i
  have hG : ContDiffOn ℝ ∞ G Ω := hW.comp T.contDiff.contDiffOn (fun _ hx => hx)
  intro u hu
  have hz : T.symm u ∈ Ω := by
    change T (T.symm u) ∈ (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source
    simpa only [T.apply_symm_apply] using hu
  have hF := hf.contDiffAt (ho.mem_nhds hz)
  have hG' := hG.contDiffAt (ho.mem_nhds hz)
  have hJ : ContDiffAt ℝ ∞ regularChartJacobian (fderiv ℝ f (T.symm u)) :=
    (analyticAt_regularChartJacobian (hr _ hz).1).contDiffAt
  have hcov := (hJ.fderiv_right (m := ∞) (by simp)).comp (T.symm u) (hF.fderiv_right (m := ∞) (by simp))
  have hvar : ContDiffAt ℝ ∞ (simonShapeFrameVariation hk G a) (T.symm u) := by
    induction a using Fin.cases with
    | zero => exact hG'.fderiv_right (by simp)
    | succ j =>
      let L := (simonBaseCoordinate n j).comp ((ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap)
      exact ((ContinuousLinearMap.smulRightL ℝ (Vec (k+n)) (Vec (d+n)) L).contDiff.contDiffAt).comp _ hG'
  exact ((hcov.clm_apply hvar).comp u T.symm.contDiff.contDiffAt).contDiffWithinAt

end SimonPhysicalSlice
end Schauder.Analyticity
