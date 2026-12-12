import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonNormalizedChartActualDerivative
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonNormalizedChartRootAgreement
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonNormalizedChartCoverage
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonReverseChartCore

/-! # Uniform inversion on the nearest-witness core of a solved annulus -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

set_option cleanup.letToHave false in
set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 120000 in
/-- The inverse-chart thresholds are uniform over all normalized targets in
the nearest-witness core. The graph and chosen gauge are kept fixed during
inversion, and physical root uniqueness identifies the normal with that of
the glued slice. -/
theorem HasSimonGaugeModelGeometry.exists_horizontal_core_in_global_slice
    {U : Set ↥(linkDegreeOneSubspace A k)} (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hU : IsOpen U) (h0 : 0 ∈ U) (hv0 : v 0 = 0) :
    let C₀ := annularChartCover A
    let B := ↥(linkDegreeOneSubspace A k)
    let Θ := fun z : B × Γ => linkDirection (v z.1) z.2
    let T := fun z : B × Γ => linkPolarNormalTransportAt (v z.1) z.2
    ∃ a μ : ℝ, 0 < a ∧ 0 < μ ∧ ∀ {chart : NormalizedLinkChart A k}
      {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
      {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
      {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B}
      (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
      (c : SimonAnnularCenter n τ) {η δ E : ℝ}
      (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val E),
      (∀ j, UnitAnnulusHorizontalChartSmall A (C₀.index j) (witnessHorizontalDomain C₀ j)
        u.horizontal a) →
      (∀ e ∈ ball ((1,0) : Point n) (1/8), ‖u.gauge e‖ < a ∧ ‖fderiv ℝ u.gauge e‖ ≤ a) →
      (∀ e ∈ ball ((1,0) : Point n) (1/8),
        HasPhysicalAngularRoots Θ T u.horizontal μ e (u.gauge e) (u.normal e)) →
      (∀ e ∈ ball ((1,0) : Point n) (1/8),
        spineRescale c.val.2 c.val.1 e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) →
      EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val) →
      EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val) →
      ∀ z : UnitAnnulusPhysicalBase Γ n, (z.1,z.2.2) ∈ ball ((1,0) : Point n) (1/16) →
        (Φ c.val.2,c.val.2) + c.val.1 • unitAnnulusHorizontalGraph u.horizontal z ∈
          range P.parametrization ∧
        ∃ e ∈ ball ((1,0) : Point n) (1/8), ∃ θ : Γ,
          unitAnnulusHorizontalGraph u.horizontal z = simonSlicePoint v u.normal u.gauge e θ := by
  classical
  intro C₀ B Θ T
  obtain ⟨aRoot,μ,haRoot,hμ,hRecognize⟩ := hgeom.exists_solvedAnnulus_normal_eq_of_common_root_ball hU h0 hv0
  obtain ⟨_,_,_,_,hΘ,hT,_⟩ := hgeom
  have hModel (θ : Γ) : Θ (0,θ) = θ.val ∧ T (0,θ) = 1 := by
    change linkDirection (v 0) θ = θ.val ∧ linkPolarNormalTransportAt (v 0) θ = 1
    rw [hv0, linkPolarNormalTransportAt_zero hsphere θ]
    exact ⟨by simp [linkDirection, hsphere θ],rfl⟩
  obtain ⟨D,parent,hIdx,hCore,hBase,hCover⟩ := C₀.exists_reverse_horizontal_cover n
  let base := unitAnnulusChartBaseProjL l n
  let V := base ⁻¹' ball ((1,0) : Point n) (1/8)
  have hV : IsOpen V := isOpen_ball.preimage base.continuous
  let K := fun j : Fin D.count => unitAnnulusClosedChartCore (n := n) D j (15/16) (17/16) (1/16)
  have hLocal (j : Fin D.count) := exists_uniform_unitAnnulusNormalizedChart_gauge_fderiv_close
    A hsphere (D.index j) Θ T hU h0 (hΘ _) (hT _) hModel
    (isOpen_witnessHorizontalDomain C₀ (parent j)) hV (hCore j).1 (hCore j).2 (hBase j)
    (fun _ hw => unitAnnulusClosedChartCore_pos_source D j (by norm_num) hw)
    hμ (by norm_num : (0 : ℝ) < 1/2) (by norm_num : (0 : ℝ) < 1/16)
  choose aLocal haLocal hInverse using hLocal
  have hFinite (s : Finset (Fin D.count)) : ∃ a > 0, a ≤ aRoot ∧ ∀ j ∈ s, a ≤ aLocal j := by
    induction s using Finset.induction_on with
    | empty => exact ⟨aRoot,haRoot,le_rfl,by simp⟩
    | @insert j s hj ih =>
      obtain ⟨a,ha,haU,haL⟩ := ih
      refine ⟨min a (aLocal j),lt_min ha (haLocal j),(min_le_left _ _).trans haU,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (haL i hi)
  obtain ⟨a,ha,haU,haCover⟩ := hFinite Finset.univ
  refine ⟨a,μ,ha,hμ,?_⟩
  intro chart M Φ b bounds σ τ ε R C Cs q P c η δ E u hGraph hGauge hActual hInside hHeight hG z hz
  obtain ⟨j,p,hp,hAngle⟩ := hCover z hz
  let target : ℝ × Vec l × Vec n := (z.1,p,z.2.2)
  obtain ⟨x₀,_,r,hr,_,hBall,hTarget,hBranch⟩ := hInverse j target hp
  let g : (ℝ × Vec l × Vec n) → Vec d × B := fun x => u.gauge (base x)
  have haJ := haCover j (Finset.mem_univ _)
  have hSmall : UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C₀ (parent j))
      u.horizontal (aLocal j) := by
    rw [hIdx j]
    exact (hGraph (parent j)).mono haJ
  have hIn (x) (hx : x ∈ ball x₀ r) : (x.1,x.2.2) ∈ ball ((1,0) : Point n) (1/8) :=
    hBall hx
  have hNorm (x) (hx : x ∈ ball x₀ r) : (x.1,x.2.2) ∈ unitAnnulusNormalizedBase n :=
    closedBall_subset_unitAnnulusNormalizedBase n (ball_subset_closedBall (hIn x hx))
  have hSmooth : ContDiffOn ℝ ∞ g (ball x₀ r) :=
    u.gauge_smooth.comp base.contDiff.contDiffOn hNorm
  have hVal (x) (hx : x ∈ ball x₀ r) : ‖g x‖ < aLocal j :=
    (hGauge _ (hIn x hx)).1.trans_le haJ
  have hSlope (x) (hx : x ∈ ball x₀ r) : ‖fderiv ℝ g x‖ ≤ aLocal j := by
    have hOpen : IsOpen (unitAnnulusNormalizedBase n) := isOpen_Ioo.prod isOpen_ball
    have hDiff := ((u.gauge_smooth _ (hNorm x hx)).contDiffAt
      (hOpen.mem_nhds (hNorm x hx))).differentiableAt (by simp)
    exact (norm_fderiv_unitAnnulusGaugeLift_le hDiff).trans ((hGauge _ (hIn x hx)).2.trans haJ)
  obtain ⟨w,hw,hCenter,hRoots⟩ := hBranch u.horizontal hSmall g hSmooth hVal hSlope
  have hRoot (x) (hx : x ∈ ball x₀ r) := (hRoots x hx).2.1
  have hDerivative (x) (hx : x ∈ ball x₀ r) := (hRoots x hx).2.2
  have hMatched (x) (hx : x ∈ ball x₀ r) := hRecognize u
    (fun j => (hGraph j).mono haU) (x.1,x.2.2) (hNorm x hx) ((hGauge _ (hIn x hx)).1.trans_le haU)
    (hActual _ (hIn x hx)) (A.param (D.index j) x.2.1)
    (unitAnnulusDecodeIntersectionRoot A (D.index j) x₀.2.1 x.2.1 (w x)) (hRoots x hx).1 (hRoot x hx)
  have hLift := P.mem_range_parametrization_of_horizontal_chart_inverse_at_target c u hHeight hG
    hInside (D.index j) x₀.2.1 x₀ w hr hIn hw hRoot hMatched hCenter hDerivative target hTarget
  simpa only [target,hAngle] using hLift

end Schauder.Analyticity
