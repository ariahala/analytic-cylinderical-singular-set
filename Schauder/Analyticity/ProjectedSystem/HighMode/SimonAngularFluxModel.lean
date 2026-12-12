import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxFormula
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighHessian
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelFrameFirstVariation

/-! # Vanishing of the physical angular height flux at the reference cone -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Matrix Set
open scoped InnerProductSpace Topology

open private hasDerivAt_density_slotRay from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightCovectorSlots

noncomputable section

variable {k l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pure normal changes of the independent angular gradient are perpendicular
to every undeformed cone column. Their first area variation vanishes pointwise. -/
theorem simonAreaCovector_zero_angularNormal (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source)
    (W : Vec l →L[ℝ] Vec d) (hW : ∀ ξ, W ξ ∈ sphericalNormalFiber Γ (A.param i x)) :
    fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x) 0 (simonAreaAngularGradientSlot W) = 0 := by
  let e := simonCovariantAreaFirstJetDensity (n := n) A v hk i x
  let w : SimonAreaFirstJet E n d l := simonAreaAngularGradientSlot W
  change fderiv ℝ e 0 w = 0
  by_cases hd : DifferentiableAt ℝ e 0
  · let F := simonSliceEuclideanJetFrame A v hk i x (0 : E) (0 : Point n →L[ℝ] Vec d) 0 0 0 0
    let H := simonModelHighFrameVelocity hk (0 : Point n →L[ℝ] Vec d) W
    let u (j : Fin (k+n)) := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
    let D := fderiv ℝ (fun y => (A.param i y).val) x
    have horth (j z : Fin (k+n)) : ⟪F j, H z⟫_ℝ = 0 := by
      have hθ : ⟪(A.param i x).val, W (u z).2⟫_ℝ = 0 :=
        hW _ _ (Submodule.subset_span (mem_insert _ _))
      have hT : D (u j).2 ∈ linkVelocities Γ (A.param i x) := by
        rw [A.linkVelocities_eq_range_chartDerivative hx]
        exact ⟨_, rfl⟩
      have hD : ⟪D (u j).2, W (u z).2⟫_ℝ = 0 :=
        hW _ _ (Submodule.subset_span (mem_insert_of_mem _ hT))
      rw [show F j = _ from simonSliceEuclideanJetFrame_zero_apply hsphere v hv n hk i x j]
      change ⟪(splitCoords d n).symm ((u j).1.1 • (A.param i x).val + D (u j).2,(u j).1.2),
        (splitCoords d n).symm (0 + W (u z).2,0)⟫_ℝ = 0
      simp only [inner_splitCoords_symm, zero_add, inner_add_left, real_inner_smul_left,
        hθ, hD, inner_zero_right, mul_zero, add_zero]
    have hmetric : (fun j z => ⟪F j,H z⟫_ℝ + ⟪H j,F z⟫_ℝ) = (0 : Matrix _ _ ℝ) := by
      ext j z
      change ⟪F j,H z⟫_ℝ + ⟪H j,F z⟫_ℝ = 0
      have hswap : ⟪H j,F z⟫_ℝ = ⟪F z,H j⟫_ℝ := real_inner_comm _ _
      rw [hswap, horth, horth, add_zero]
    have hmodel : modelFrameFirstVariation F H = 0 := by
      simp only [modelFrameFirstVariation, hmetric, mul_zero, trace_zero, zero_div]
    have hp : 0 < (gram ℝ F).det := det_gram_simonSliceEuclideanJetFrame_zero_pos hsphere v hv n hk i hx
    have hFrame := hasDerivAt_relativeGramArea_modelFrameFirstVariation F H hp
    have hdet : (gram ℝ F).det = (linkChartMetric (A.param i) x).det :=
      det_gram_simonSliceEuclideanJetFrame_zero hsphere v hv n hk i hx
    have hRay (s : ℝ) : e (s • w) =
        Real.sqrt (gram ℝ (fun j => F j + s • H j)).det / Real.sqrt (gram ℝ F).det := by
      have ha := simonSliceEuclideanJetFrame_pureHeight hsphere v hv hk i x (0 : Vec d)
        (0 : Point n →L[ℝ] Vec d) W s
      have hbase : s • (0 : Point n →L[ℝ] Vec d) = 0 := by
        apply ContinuousLinearMap.ext
        intro y
        simp only [smul_apply, zero_apply, smul_zero]
      simp only [hbase, smul_zero] at ha
      have hs : s • w = simonAreaAngularGradientSlot (s • W) :=
        (simonAreaAngularGradientSlot.map_smul s W).symm
      rw [hs]
      change simonSliceEuclideanJetDensity A v hk i x 0 0 0 0 0
        ((fderiv ℝ (fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection) x).flip 0 + s • W) / _ = _
      rw [map_zero, zero_add, simonSliceEuclideanJetDensity, ha, hdet]
    rw [hmodel] at hFrame
    have hZero := hFrame.congr_of_eventuallyEq (Eventually.of_forall hRay)
    have hw := hasDerivAt_density_slotRay hd.hasFDerivAt w
    simpa only [zero_add] using hw.unique (by simpa only [zero_add] using hZero :
      HasDerivAt (fun s : ℝ => e (0 + s • w)) 0 0)
  · rw [fderiv_zero_of_not_differentiableAt hd, zero_apply]

/-- The reference cone has zero angular height flux on every chart core. -/
theorem simonAngularFluxComponent_model_zero (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : E → NormalSection Γ) (hv : v 0 = 0) (hk : k = l+1) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source) (a : Fin l) (b : Fin d) :
    simonAngularFluxComponent A i x (fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x) 0) a b = 0 := by
  let N := sphericalNormalFiber Γ (A.param i x)
  let W := chartCoordinateVariation a (N.starProjection (EuclideanSpace.single b 1))
  have hW (ξ : Vec l) : W ξ ∈ N :=
    N.smul_mem _ (N.starProjection_apply_mem _)
  exact mul_eq_zero_of_right _ (simonAreaCovector_zero_angularNormal hsphere v hv hk i hx W hW)

end
end Schauder.Analyticity
