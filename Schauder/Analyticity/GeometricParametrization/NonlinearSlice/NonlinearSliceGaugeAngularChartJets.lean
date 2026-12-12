import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeEndpointFields

/-! # Chart derivatives of the selected physical intersection root -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The physical normal in coordinates for the trial, angle, radius, and spine. -/
def unitAnnulusRootNormalChart (A : LinkAtlas l Γ) (i : Fin A.count)
    (z : ℝ → Vec d → B → UnitAnnulusPhysicalBase Γ n → UnitAnnulusPhysicalRoot Γ)
    (t : ℝ) (e : UnitAnnulusSliceParameters B l d n) : Vec d :=
  (z t e.1 e.2.1.1 (unitAnnulusTrialBase A i e)).2.2

set_option cleanup.letToHave false in
set_option maxHeartbeats 900000 in
set_option synthInstance.maxHeartbeats 60000 in
/-- Each selected endpoint normal is smooth in all chart coordinates, including
the angle. At equal trials its signed difference satisfies the atlas jet bounds
even on the boundary of the closed angular core. -/
theorem UnitAnnulusPhysicalComparisonAtlas.Realizes.chartJets
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
    (h : D.Realizes h₀ h₁ a) (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a)
    (hsmall : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ D.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ D.threshold)
    (j : Fin C.count) (e : UnitAnnulusSliceParameters B l d n)
    (ha : ‖e.1‖ < D.threshold) (hb : ‖e.2.1.1‖ < D.threshold)
    (hq : e.2.1.2 ∈ closedBall (C.center j) (C.radius j))
    (hr : e.2.2.1 ∈ Ioo (1/2 : ℝ) 2) (hy : e.2.2.2 ∈ ball 0 1) :
    (∀ t ∈ Ioo (-1 : ℝ) 2, ContDiffAt ℝ ∞ (unitAnnulusRootNormalChart A (C.index j) F.root t) e) ∧
    ∀ k, ‖iteratedFDeriv ℝ k (unitAnnulusRootNormalChart A (C.index j) F.root 1 -
      unitAnnulusRootNormalChart A (C.index j) F.root 0) e‖ ≤ D.bound k * a := by
  obtain ⟨z, hz, hcharts⟩ := h
  let i := C.index j
  let E := UnitAnnulusSliceParameters B l d n
  obtain ⟨c, hc, hcov⟩ := D.covers j (e.2.2.1, e.2.1.2, e.2.2.2)
    ⟨⟨hr.1.le, hr.2.le⟩, hq, ball_subset_closedBall hy⟩
  let V := ball (unitAnnulusSliceModelParameters B (d := d) c.val) (D.chart j c hc).radius
  have heV : e ∈ V := hcov e.1 e.2.1.1 ha hb
  obtain ⟨g, hg, hdecode, hbound⟩ := hcharts j c hc
  let φ (t : ℝ) (p : E) := unitAnnulusTrialDisplacement A i c.val.2.1 p (g (t,p))
  have hag : ∀ᶠ p : E in 𝓝 e, ‖p.1‖ < D.threshold :=
    (isOpen_lt (continuous_fst.norm) continuous_const).mem_nhds ha
  have hbg : ∀ᶠ p : E in 𝓝 e, ‖p.2.1.1‖ < D.threshold :=
    (isOpen_lt (continuous_fst.comp (continuous_fst.comp continuous_snd)).norm continuous_const).mem_nhds hb
  have hrg : ∀ᶠ p : E in 𝓝 e, p.2.2.1 ∈ Ioo (1/2 : ℝ) 2 :=
    (isOpen_Ioo.preimage (continuous_fst.comp (continuous_snd.comp continuous_snd))).mem_nhds hr
  have hyg : ∀ᶠ p : E in 𝓝 e, p.2.2.2 ∈ ball 0 1 :=
    (isOpen_ball.preimage (continuous_snd.comp (continuous_snd.comp continuous_snd))).mem_nhds hy
  have hlocal (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
      unitAnnulusRootNormalChart A i F.root t =ᶠ[𝓝 e] φ t := by
    filter_upwards [isOpen_ball.mem_nhds heV, hag, hbg, hrg, hyg] with p hpV hpa hpb hpr hpy
    let x := unitAnnulusTrialBase A i p
    have hx : x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
      ⟨⟨hpr.1.le, hpr.2.le⟩, mem_univ _, ball_subset_closedBall hpy⟩
    have hroot := (D.root h₀ h₁ hsmall t ht x hx p.1 p.2.1.1 hpa hpb).unique
      (F.isRoot t ht x hx p.1 p.2.1.1 hpa hpb) (hz t ht x hx p.1 p.2.1.1 hpa hpb)
    exact congrArg (fun w : UnitAnnulusPhysicalRoot Γ => w.2.2)
      (hroot.trans (hdecode t ht p hpV hx hpa hpb).symm)
  constructor
  · intro t ht
    have hg' : ContDiffOn ℝ ∞ (fun p : E => g (t,p)) V :=
      hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hp => ⟨ht,hp⟩)
    have hν : ContDiff ℝ ∞ (fun w : UnitAnnulusSliceUnknowns A i c.val.2.1 => w.2.2.val) :=
      (Submodule.subtypeL (sphericalNormalFiber Γ (A.param i c.val.2.1))).contDiff.comp contDiff_snd.snd
    have hφ : ContDiffOn ℝ ∞ (φ t) V :=
      (D.chart j c hc).normalSmooth.clm_apply (hν.comp_contDiffOn hg')
    exact (hφ.contDiffAt (isOpen_ball.mem_nhds heV)).congr_of_eventuallyEq (hlocal t ht)
  · intro k
    have hδ := (hlocal 1 (by constructor <;> norm_num)).sub (hlocal 0 (by constructor <;> norm_num))
    rw [(hδ.iteratedFDeriv ℝ k).eq_of_nhds]
    exact (hbound k 0 le_rfl zero_le_one).1 k le_rfl e heV

end Schauder.Analyticity
