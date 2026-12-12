import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightJetPath
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RadialPowerDivergence

/-! # The scaled complementary height equation in independent angular jets -/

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

/-- The signed Riemannian integral of the independent height-jet derivative
on a normal angular test. Index zero tests the height and angular derivative.
Successor indices test the isolated base derivatives. -/
noncomputable def intrinsicNormalHeightCoefficient (D : AnnularChartCover A) (hk : k = l+1)
    (u : SmoothNormalSection A) (a : Fin ((n+1)+1)) (p : Point n) : ℝ :=
  ∫ θ, simonPrecompactAngularFunction D
    (fun i x => deriv (P.normalHeightJetDensityPath hk (D.index i) u a p x) 0) θ ∂A.riemannianVolume

variable {P} {D : AnnularChartCover A} {smallness distortion : ℝ}
namespace EmbeddedRegularSlice

set_option maxHeartbeats 900000 in
set_option cleanup.letToHave false in
/-- Recovering the physical height coefficient from its Riemannian angular
integral restores the radius power; the value/angular source loses one power. -/
theorem weightedShapeCoefficient_normalHeight_eq (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (u : SmoothNormalSection A)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    {p : Point n} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ) (a : Fin ((n+1)+1)) :
    P.weightedShapeCoefficient D hk (P.normalHeightShape u) a p =
      (p.1^l / Fin.cases p.1 (fun _ => 1) a) * P.intrinsicNormalHeightCoefficient D hk u a p := by
  let T := simonEuclideanChartCoords n hk
  let W := P.normalHeightShape u
  let g (i : Fin D.count) (x : Vec l) := deriv (P.normalHeightJetDensityPath hk (D.index i) u a p x) 0
  let m (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  let s : ℝ := Fin.cases p.1 (fun _ => 1) a
  have hs : s ≠ 0 := by cases a using Fin.cases <;> simp [s,hp.1.1.ne']
  have hr : p.1^l ≠ 0 := pow_ne_zero _ hp.1.1.ne'
  have hflux (j : Fin D.count) (x : Vec l) (hx : x ∈ (A.param (D.index j)).source) :
      P.shapeCoefficient hk W (D.index j) a (p,x) = (p.1^l/s) * m j x * g j x := by
    let i := D.index j
    have hz : T.symm (p,x) ∈ simonEuclideanChartSource A n τ hk i := by
      change T (T.symm (p,x)) ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
      rw [T.apply_symm_apply]
      exact ⟨hp,hx⟩
    have hi := (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) hz).2
    have hd := (P.hasDerivAt_normalHeightJetDensityPath hk i u hU hmodel hp hx (hb ⟨p,hp⟩) hi a).deriv
    have hm : m j x ≠ 0 := (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
    have hg : g j x = s * P.shapeCoefficient hk W i a (p,x) / (p.1^l*m j x) := by
      refine hd.trans ?_
      cases a using Fin.cases <;> simp [s,W,m,i]
    rw [hg]
    field_simp [hs,hr,hm]
    ring
  exact sum_integral_simonPrecompactAngularCell_eq_mul_integral D
    (fun i x => P.shapeCoefficient hk W (D.index i) a (p,x)) g (div_ne_zero hr hs)
    (fun i => (P.contDiffOn_shapeCoefficient E hk p₀ W (D.index i)
      (P.contDiffOn_normalHeightShape hk hU hmodel hb u (D.index i)) a).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx => ⟨hp,hx⟩)) hflux

set_option maxHeartbeats 900000 in
set_option cleanup.letToHave false in
/-- The actual scaled high Euler equation, tested against every smooth high
normal section of the link. The source is the angular weak-adjoint pairing
with that section and its angular derivative. -/
theorem scaled_intrinsicHighHeightEquation (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) (u : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hsphere 0 u)) (p : SimonAnnularCenter n τ) :
    let C := P.intrinsicNormalHeightCoefficient D hk u
    (l : ℝ) * C (0 : Fin (n+1)).succ p.val + p.val.1 * ∑ j : Fin (n+1),
      dirDeriv (coordDir n j) (C j.succ) p.val = C 0 p.val := by
  intro C
  let F := P.weightedShapeCoefficient D hk (P.normalHeightShape u)
  let O := Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ
  have hopen : IsOpen O := isOpen_Ioo.prod isOpen_ball
  have he (j : Fin (n+1)) : F j.succ =ᶠ[𝓝 p.val] fun x => x.1^l * C j.succ x := by
    filter_upwards [hopen.mem_nhds p.property] with x hx
    simpa only [Fin.cases_succ,div_one,F,C] using E.weightedShapeCoefficient_normalHeight_eq hk p₀ u hU hmodel hb hx j.succ
  have hc (j : Fin (n+1)) : DifferentiableAt ℝ (C j.succ) p.val := by
    have hs := (E.contDiffOn_weightedShapeCoefficient hk p₀ (P.normalHeightShape u)
      (P.contDiffOn_normalHeightShape hk hU hmodel hb u) j.succ).contDiffAt (hopen.mem_nhds p.property)
    have hr : ContDiffAt ℝ ∞ (fun x : Point n => x.1^l) p.val := contDiffAt_fst.pow l
    have hD : ContDiffAt ℝ ∞ (fun x : Point n => F j.succ x / x.1^l) p.val :=
      hs.div hr (pow_ne_zero _ p.property.1.1.ne')
    apply (hD.differentiableAt (by simp)).congr_of_eventuallyEq
    filter_upwards [he j,hopen.mem_nhds p.property] with x hx hxo
    exact ((div_eq_iff (pow_ne_zero _ hxo.1.1.ne')).mpr (hx.trans (mul_comm _ _))).symm
  have hdiv := (E.highHeightBalance hM hk p₀ hU hmodel hb u hu p).2
  change (∑ j : Fin (n+1), dirDeriv (coordDir n j) (F j.succ) p.val) = F 0 p.val at hdiv
  have hj (j : Fin (n+1)) := (he j).fderiv_eq (𝕜 := ℝ)
  simp only [dirDeriv,hj] at hdiv
  have h := radial_mul_divergence_pow l (fun j => C j.succ) p.val hc
  have hsource : F 0 p.val = (p.val.1^l / p.val.1) * C 0 p.val :=
    E.weightedShapeCoefficient_normalHeight_eq hk p₀ u hU hmodel hb p.property 0
  rw [show (∑ j : Fin (n+1), dirDeriv (coordDir n j) (fun x => x.1^l * C j.succ x) p.val) = F 0 p.val from hdiv,
    hsource] at h
  have hs : p.val.1 * (p.val.1^l / p.val.1 * C 0 p.val) = p.val.1^l * C 0 p.val := by
    field_simp [p.property.1.1.ne']
  rw [hs] at h
  exact mul_left_cancel₀ (pow_ne_zero _ p.property.1.1.ne') h.symm

end EmbeddedRegularSlice
end SimonPhysicalSlice
end Schauder.Analyticity
