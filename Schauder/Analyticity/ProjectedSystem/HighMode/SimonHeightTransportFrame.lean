import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightEulerLagrange
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanJetDensity

/-! # Height perturbations of the normalized physical frame -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

open private fderiv_prod_apply_eq_add_fixed from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalSliceTangentVectors

set_option maxHeartbeats 950000 in
set_option cleanup.letToHave false in
/-- The derivative of the transported height direction, with its angular
column divided by the radius, splits into the label and angular derivatives
of the single physical polar transport. -/
theorem fderiv_heightTransportChart_angularDilation (hk : k = l+1) (i : Fin A.count)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i)
    (hb : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U) (a : Vec d) (s : Vec (k+n)) :
    let T := simonEuclideanChartCoords n hk
    let p := (T z).1
    let x := (T z).2
    let β := fun y => (P.gauge y).2
    let L := fun (b : ↥(linkDegreeOneSubspace A k)) (x' : Vec l) => linkPolarNormalTransportAt (v b) (A.param i x')
    (fderiv ℝ (P.heightTransportChart hk i) z).flip a (simonEuclideanAngularDilation n hk p.1⁻¹ s) =
      (splitCoords d n).symm ((fderiv ℝ (fun b => L b x) (β p) (fderiv ℝ β p (T s).1)) a +
        p.1⁻¹ • (fderiv ℝ (L (β p)) x (T s).2) a,0) := by
  intro T p x β L
  let Ξ := (splitCoords d n).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec n))
  let V := ContinuousLinearMap.compL ℝ (Vec d) (Vec d) (Vec (d+n)) Ξ
  let Z (y : Point n × Vec l) := (β y.1,y.2)
  obtain ⟨_,_,_,hg⟩ := hmodel
  have ho := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hβ : DifferentiableAt ℝ β p :=
    (P.gauge_smooth.contDiffAt (ho.mem_nhds (simonBase_subset_iUnion_physicalAnnularBaseBall τ hz.1))).snd.differentiableAt (by simp)
  have hL : DifferentiableAt ℝ (Function.uncurry L) (β p,x) :=
    ((hg.2.2.1 i).contDiffAt ((hU.prod (A.param i).open_source).mem_nhds ⟨hb,hz.2⟩)).differentiableAt (by simp)
  have hZ := (hβ.hasFDerivAt.comp (p,x) (hasFDerivAt_fst (𝕜 := ℝ))).prodMk (hasFDerivAt_snd (𝕜 := ℝ))
  have hF := (V.hasFDerivAt.comp (p,x) (hL.hasFDerivAt.comp (p,x) hZ)).comp z T.hasFDerivAt
  have hD : fderiv ℝ (P.heightTransportChart hk i) z = _ := hF.fderiv
  rw [hD]
  let s' := simonEuclideanAngularDilation n hk p.1⁻¹ s
  change Ξ ((fderiv ℝ (Function.uncurry L) (β p,x) (fderiv ℝ β p (T s').1,(T s').2)) a) = _
  rw [show T s' = ((T s).1,p.1⁻¹ • (T s).2) from simonEuclideanChartCoords_angularDilation_apply hk p.1⁻¹ s]
  rw [fderiv_prod_apply_eq_add_fixed hL]
  simp only [Function.uncurry_apply_pair,map_smul,smul_apply,add_apply]
  rfl

end SimonPhysicalSlice

/-- Area of any physical frame factors by the same radial conical power
after normalizing its angular columns. -/
theorem regularChartJacobian_eq_angularNormalized {l k n D : ℕ}
    (hk : k = l+1) (L : Vec (k+n) →L[ℝ] Vec D) {r : ℝ} (hr : 0 < r) :
    regularChartJacobian L = r^l * regularChartJacobian (L.comp (simonEuclideanAngularDilation n hk r⁻¹)) := by
  have he : (L.comp (simonEuclideanAngularDilation n hk r⁻¹)).comp (simonEuclideanAngularDilation n hk r) = L := by
    ext w : 1
    change L (simonEuclideanAngularDilation n hk r⁻¹ (simonEuclideanAngularDilation n hk r w)) = L w
    congr 1
    apply (simonEuclideanChartCoords n hk).injective
    rw [simonEuclideanChartCoords_angularDilation_apply,simonEuclideanChartCoords_angularDilation_apply,
      smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  conv_lhs => rw [← he]
  rw [regularChartJacobian_eq_normDet,regularChartJacobian_eq_normDet]
  change ((L.comp _).toLinearMap ∘ₗ (simonEuclideanAngularDilation n hk r).toLinearMap).normDet = _
  rw [LinearMap.normDet_comp_of_finrank_eq _ _ rfl,LinearMap.normDet_eq_norm_det,
    det_simonEuclideanAngularDilation,norm_pow,Real.norm_of_nonneg hr.le,mul_comm]

end Schauder.Analyticity
