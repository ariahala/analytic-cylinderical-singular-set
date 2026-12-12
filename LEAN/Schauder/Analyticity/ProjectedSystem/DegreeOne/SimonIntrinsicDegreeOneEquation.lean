import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneValueJet
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneJetFlux
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RadialPowerDivergence

/-! # The degree-one equation for the independent derivatives of the area density -/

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



set_option maxHeartbeats 1300000
set_option cleanup.letToHave false

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The angular integral of the independent scaled label-gradient derivative,
evaluated in a fixed degree-one direction. -/
noncomputable def intrinsicDegreeOneCurrent (D : AnnularChartCover A) (hk : k = l+1)
    (u : ↥(linkDegreeOneSubspace A k)) (j : Fin (n+1)) (p : Point n) : ℝ :=
  ∫ θ, simonPrecompactAngularFunction D
    (fun i x => deriv (P.labelJetDensityPath hk (D.index i) j p x u) 0) θ ∂A.riemannianVolume

/-- The angular integral of the independent label-value derivative.
Every derivative slot is frozen. -/
noncomputable def intrinsicDegreeOneSource (D : AnnularChartCover A) (hk : k = l+1)
    (u : ↥(linkDegreeOneSubspace A k)) (p : Point n) : ℝ :=
  ∫ θ, simonPrecompactAngularFunction D
    (fun i x => deriv (P.degreeOneValueJetDensityPath hk (D.index i) p x u) 0) θ ∂A.riemannianVolume

variable {P}

namespace EmbeddedRegularSlice

/-- The two raw weighted variation coefficients have the intrinsic current and
source as their angular integrals, with exactly one extra radius in the flux. -/
theorem weightedDegreeOneCoefficients_eq (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) (u : ↥(linkDegreeOneSubspace A k)) :
    (∀ j : Fin (n+1), P.weightedShapeCoefficient D hk (P.degreeOneVelocity u) j.succ p.val =
      p.val.1^k * P.intrinsicDegreeOneCurrent D hk u j p.val) ∧
    P.weightedShapeCoefficient D hk (P.degreeOneVelocity u) 0 p.val = p.val.1^l * P.intrinsicDegreeOneSource D hk u p.val := by
  let W := P.degreeOneVelocity u
  let F (a : Fin ((n+1)+1)) (i : Fin D.count) (x : Vec l) := P.shapeCoefficient hk W (D.index i) a (p.val,x)
  have hF (a i) : ContinuousOn (F a i) (A.param (D.index i)).source :=
    (P.contDiffOn_shapeCoefficient E hk p W (D.index i) (P.contDiffOn_degreeOneVelocity hU hgeom hb u _) a).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨p.property,hx⟩)
  constructor
  · intro j
    apply sum_integral_simonPrecompactAngularCell_eq_mul_integral D (F j.succ) _ (pow_ne_zero _ p.property.1.1.ne') (hF _)
    intro i x hx
    let T := simonEuclideanChartCoords n hk
    have hz : T.symm (p.val,x) ∈ simonEuclideanChartSource A n τ hk (D.index i) := by
      change T (T.symm (p.val,x)) ∈ (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param (D.index i)).source
      rw [T.apply_symm_apply]
      exact ⟨p.property,hx⟩
    have hi := (P.euclideanLinkChart_smooth_fullRank hk (D.index i) (E.smooth_immersion _) hz).2
    exact (P.shapeCoefficient_degreeOne_succ_eq_labelJetDeriv hk (D.index i) j hU hgeom
      p.property hx (hb p) hi u).trans (congrArg (fun m : ℕ => p.val.1^m *
        Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
        deriv (P.labelJetDensityPath hk (D.index i) j p.val x u) 0) hk.symm)
  · apply sum_integral_simonPrecompactAngularCell_eq_mul_integral D (F 0) _ (pow_ne_zero _ p.property.1.1.ne') (hF _)
    intro i x hx
    have hd := (P.hasDerivAt_degreeOneValueJetDensityPath E hk (D.index i) hU hgeom hb p.property hx u).deriv
    have hm := (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
    have hden := mul_ne_zero (pow_ne_zero l p.property.1.1.ne') hm
    exact ((eq_div_iff hden).mp hd).symm.trans (mul_comm _ _)

private theorem eventuallyEq_degreeOneFlux (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) (u : ↥(linkDegreeOneSubspace A k)) (j : Fin (n+1)) :
    P.weightedShapeCoefficient D hk (P.degreeOneVelocity u) j.succ =ᶠ[𝓝 p.val]
      fun z => z.1^k * P.intrinsicDegreeOneCurrent D hk u j z := by
  filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds p.property] with z hz
  exact (E.weightedDegreeOneCoefficients_eq hk hU hgeom hb ⟨z,hz⟩ u).1 j

/-- The intrinsic degree-one current is smooth at each positive-radius base point. -/
theorem contDiffAt_intrinsicDegreeOneCurrent (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) (u : ↥(linkDegreeOneSubspace A k)) (j : Fin (n+1)) :
    ContDiffAt ℝ ∞ (P.intrinsicDegreeOneCurrent D hk u j) p.val := by
  have hraw := (E.contDiffOn_weightedShapeCoefficient hk p (P.degreeOneVelocity u)
    (P.contDiffOn_degreeOneVelocity hU hgeom hb u) j.succ).contDiffAt
    ((isOpen_Ioo.prod isOpen_ball).mem_nhds p.property)
  apply (hraw.div (contDiffAt_fst.pow k) (pow_ne_zero _ p.property.1.1.ne')).congr_of_eventuallyEq
  filter_upwards [E.eventuallyEq_degreeOneFlux hk hU hgeom hb p u j,
      (isOpen_Ioo.prod isOpen_ball).mem_nhds p.property] with z h hz
  exact ((div_eq_iff (pow_ne_zero k hz.1.1.ne')).2 (h.trans (mul_comm _ _))).symm

/-- The manuscript's scaled degree-one expression vanishes in every degree-one
direction for the stationary slice. The current and source use the independent
jet derivatives of its actual normalized Gram density and the link volume. -/
theorem scaled_intrinsicDegreeOneCurrent_eq_source (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v) (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) (u : ↥(linkDegreeOneSubspace A k)) :
    (k : ℝ) * P.intrinsicDegreeOneCurrent D hk u 0 p.val +
      p.val.1 * ∑ j, dirDeriv (coordDir n j) (P.intrinsicDegreeOneCurrent D hk u j) p.val =
      P.intrinsicDegreeOneSource D hk u p.val := by
  have hdiv := SimonPhysicalSlice.EmbeddedRegularSlice.divergence_degreeOneCurrent_eq_source P hU hgeom hb E hM hk p u
  have hterm (j : Fin (n+1)) := (E.eventuallyEq_degreeOneFlux hk hU hgeom hb p u j).fderiv_eq (𝕜 := ℝ)
  simp only [dirDeriv, hterm] at hdiv
  have h := radial_mul_divergence_pow k (P.intrinsicDegreeOneCurrent D hk u) p.val
    (fun j => (E.contDiffAt_intrinsicDegreeOneCurrent hk hU hgeom hb p u j).differentiableAt (by simp))
  have hh : (∑ j, dirDeriv (coordDir n j) (fun z => z.1^k * P.intrinsicDegreeOneCurrent D hk u j z) p.val) =
      P.weightedShapeCoefficient D hk (P.degreeOneVelocity u) 0 p.val := hdiv
  rw [hh, (E.weightedDegreeOneCoefficients_eq hk hU hgeom hb p u).2, ← mul_assoc,
    mul_comm p.val.1 (p.val.1^l), ← pow_succ, ← hk] at h
  exact mul_left_cancel₀ (pow_ne_zero _ p.property.1.1.ne') h.symm

end EmbeddedRegularSlice
end SimonPhysicalSlice
end Schauder.Analyticity
