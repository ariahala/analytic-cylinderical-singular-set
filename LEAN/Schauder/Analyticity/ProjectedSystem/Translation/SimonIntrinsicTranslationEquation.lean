import Schauder.Analyticity.ProjectedSystem.AreaVariation.RadialPowerDivergence
import Schauder.Analyticity.ProjectedSystem.Translation.SimonStationaryTranslationCurrent
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationJetDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume

/-! # The scaled translation equation in the independent center-jet derivative -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The component of the manuscript's translation current paired with a
transverse vector. The integral uses the Riemannian volume of the link and
the ordinary derivative obtained by varying only the independent center jet. -/
noncomputable def intrinsicTranslationCurrent (D : AnnularChartCover A)
    (hk : k = l+1) (w : Vec d) (j : Fin (n+1)) (p : Point n) : ℝ :=
  ∫ θ, simonPrecompactAngularFunction D
    (fun i x => deriv (P.translationJetDensityPath hk (D.index i) j p x w) 0) θ ∂A.riemannianVolume

variable {P}
namespace EmbeddedRegularSlice

/-- The conical radial power times the intrinsic center-jet current equals
the flux of the physical Euclidean frame. -/
theorem precompactWeightedTranslationCurrent_eq_radialPower_mul
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1) (w : Vec d) (j : Fin (n+1))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v) {p : Point n}
    (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ) (hb : (P.gauge p).2 ∈ U) :
    P.precompactWeightedTranslationCurrent D hk w j p = p.1 ^ l * P.intrinsicTranslationCurrent D hk w j p := by
  let T := simonEuclideanChartCoords n hk
  let g (i : Fin D.count) (x : Vec l) := deriv (P.translationJetDensityPath hk (D.index i) j p x w) 0
  let m (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  have hflux (i) (x) (hx : x ∈ (A.param (D.index i)).source) :
      P.translationCellFlux hk w (D.index i) j (p,x) = p.1 ^ l * m i x * g i x := by
    have hz : T.symm (p,x) ∈ simonEuclideanChartSource A n τ hk (D.index i) := by
      change T (T.symm (p,x)) ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param (D.index i)).source
      rw [T.apply_symm_apply]
      exact ⟨hp,hx⟩
    exact P.translationCellFlux_eq_jetDeriv hk (D.index i) j hU hmodel hp hx hb
      (P.euclideanLinkChart_smooth_fullRank hk (D.index i) (E.smooth_immersion (D.index i)) hz).2 w
  exact sum_integral_simonPrecompactAngularCell_eq_mul_integral D
    (fun i x => P.translationCellFlux hk w (D.index i) j (p,x)) g (pow_ne_zero l hp.1.1.ne')
    (fun i => (E.contDiffOn_translationCellFlux hk w (D.index i) j).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hp,hx⟩)) hflux

private theorem eventuallyEq_radialPower_mul_intrinsicTranslationCurrent
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1) (w : Vec d) (j : Fin (n+1))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v) (p : SimonAnnularCenter n τ)
    (hb : (P.gauge p.val).2 ∈ U) :
    P.precompactWeightedTranslationCurrent D hk w j =ᶠ[𝓝 p.val]
      fun z => z.1 ^ l * P.intrinsicTranslationCurrent D hk w j z := by
  let V : Set (Point n) := Ioo 0 (τ/16) ×ˢ ball 0 τ
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_ball
  have hb' : ContinuousAt (fun z => (P.gauge z).2) p.val :=
    (((P.gauge_smooth.mono (simonBase_subset_iUnion_physicalAnnularBaseBall τ)).contDiffAt
      (hV.mem_nhds p.property)).continuousAt).snd
  filter_upwards [hV.mem_nhds p.property, hb' (hU.mem_nhds hb)] with z hz hzb
  exact E.precompactWeightedTranslationCurrent_eq_radialPower_mul hk w j hU hmodel hz hzb

/-- The Riemannian integral of the independent center-jet variation is smooth
near every positive physical point whose label belongs to the model domain. -/
theorem contDiffAt_intrinsicTranslationCurrent (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (w : Vec d) (j : Fin (n+1)) {U : Set ↥(linkDegreeOneSubspace A k)}
    (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U) :
    ContDiffAt ℝ ∞ (P.intrinsicTranslationCurrent D hk w j) p.val := by
  have hraw := (E.contDiffOn_precompactWeightedTranslationCurrent hk w j).contDiffAt
    ((isOpen_Ioo.prod isOpen_ball).mem_nhds p.property)
  apply (hraw.div (contDiffAt_fst.pow l) (pow_ne_zero _ p.property.1.1.ne')).congr_of_eventuallyEq
  filter_upwards [E.eventuallyEq_radialPower_mul_intrinsicTranslationCurrent hk w j hU hmodel p hb,
    (isOpen_Ioo.prod isOpen_ball).mem_nhds p.property] with z hz hpos
  change P.intrinsicTranslationCurrent D hk w j z = P.precompactWeightedTranslationCurrent D hk w j z / z.1 ^ l
  exact ((div_eq_iff (pow_ne_zero l hpos.1.1.ne')).2 (hz.trans (mul_comm _ _))).symm

/-- The scaled translation Euler–Lagrange expression vanishes, paired with
every transverse direction. Here the link dimension is `l = k-1`. -/
theorem scaled_intrinsicTranslationCurrent_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (w : Vec d)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (p : SimonAnnularCenter n τ) (hb : (P.gauge p.val).2 ∈ U) :
    (l : ℝ) * P.intrinsicTranslationCurrent D hk w 0 p.val +
      p.val.1 * ∑ j, dirDeriv (coordDir n j) (P.intrinsicTranslationCurrent D hk w j) p.val = 0 := by
  have hdiv := E.divergence_precompactWeightedTranslationCurrent_eq_zero hM hk w p
  have hterm (j : Fin (n+1)) := (E.eventuallyEq_radialPower_mul_intrinsicTranslationCurrent hk w j hU hmodel p hb).fderiv_eq (𝕜 := ℝ)
  simp only [dirDeriv, hterm] at hdiv
  have h := radial_mul_divergence_pow l (P.intrinsicTranslationCurrent D hk w) p.val
    (fun j => (E.contDiffAt_intrinsicTranslationCurrent hk w j hU hmodel p hb).differentiableAt (by simp))
  rw [show (∑ j, dirDeriv (coordDir n j) (fun z => z.1 ^ l * P.intrinsicTranslationCurrent D hk w j z) p.val) = 0 from hdiv,
    mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ p.property.1.1.ne')

end EmbeddedRegularSlice
end SimonPhysicalSlice
end Schauder.Analyticity
