import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularTransition
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularGluing
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularOverlap
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessOverlapGeometryCoverage

/-! # Center, label and height on the overlap of two solved Simon annuli -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

theorem physicalAnnularCoordinates_mem_unitBall {c p : Point n} (hc : 0 < c.1)
    (hp : p ∈ physicalAnnularBaseBall c) :
    physicalAnnularCoordinates c p ∈ ball ((1,0) : Point n) (1/8) := by
  rw [← image_spineRescale_unitBaseBall hc] at hp
  obtain ⟨e,he,rfl⟩ := hp
  rwa [physicalAnnularCoordinates_spineRescale hc.ne']

/-- Expressing a physical point in two intersecting annular frames. -/
theorem physicalAnnularCoordinates_transition (c c' p : Point n) (hc : c.1 ≠ 0) :
    let e := physicalAnnularCoordinates c p
    physicalAnnularCoordinates c' p =
      ((c.1/c'.1)*e.1, c'.1⁻¹ • (c.2-c'.2) + (c.1/c'.1) • e.2) := by
  simp only [physicalAnnularCoordinates_eq]
  apply Prod.ext
  · change c'.1⁻¹ * p.1 = (c.1/c'.1) * (c.1⁻¹ * p.1)
    rw [div_eq_inv_mul,← mul_assoc,mul_assoc _ c.1 c.1⁻¹,mul_inv_cancel₀ hc,mul_one]
  · change c'.1⁻¹ • (p.2-c'.2) =
      c'.1⁻¹ • (c.2-c'.2) + (c.1/c'.1) • (c.1⁻¹ • (p.2-c.2))
    rw [smul_smul,div_eq_inv_mul,mul_assoc,mul_inv_cancel₀ hc,mul_one,← smul_add]
    congr 1
    abel

/-- The data of a solved Simon witness, including the uniqueness neighborhood
and the smaller neighborhood occupied by its actual intersections. -/
structure SolvedSimonAnnulus [CompactSpace Γ] (chart : NormalizedLinkChart A k)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (M : VarifoldMeasure (d+n))
    (Φ : Vec n → Vec d) (b : Vec n → chart.domain)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (R η δ : ℝ) (c : Point n) (E : ℝ) where
  horizontal : UnitAnnulusPhysicalBase Γ n → Vec d
  gauge : Point n → Vec d × ↥(linkDegreeOneSubspace A k)
  normal : Point n → C(Γ,Vec d)
  patch : IsHorizontalSimonPatch A (linkDirection (chart.height (b c.2)).val) (fderiv ℝ Φ c.2)
    (Φ c.2,c.2) (splitCoords d n '' (weight M).support)
    (splitCoords d n '' regularSet (k+n) (weight M).support) c.1 E horizontal
  small : ∀ q ∈ witnessParameterRegion Γ n 2, ‖horizontal q‖ ≤ δ/64
  gauge_smooth : ContDiffOn ℝ ∞ gauge (unitAnnulusNormalizedBase n)
  normal_smooth : ContDiffOn ℝ ∞ normal (unitAnnulusNormalizedBase n)
  solved : ∀ e ∈ unitAnnulusNormalizedBase n, IsSolvedPhysicalGaugeAt A hsphere k
    (fun z => linkDirection (v z.1) z.2) (fun z => linkPolarNormalTransportAt (v z.1) z.2)
    horizontal R η δ e (gauge e) (normal e)
  /-- Joint smoothness of the local normal from its mixed-chart implicit solution. -/
  normal_chart_smooth : ∀ i : Fin A.count,
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => normal z.1 (A.param i z.2))
      (unitAnnulusNormalizedBase n ×ˢ (A.param i).source)

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η δ E E' : ℝ}

/-- The localized support identity on the receiving chart, in the coordinates
of the very graph used for the solved section. -/
def SolvedSimonAnnulus.Localized {c : Point n}
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E) : Prop :=
  HasLocalizedHorizontalSimonImage (linkDirection (chart.height (b c.2)).val)
    (fderiv ℝ Φ c.2) (Φ c.2,c.2) (splitCoords d n '' (weight M).support) c.1 u.horizontal

set_option cleanup.letToHave false in
set_option maxHeartbeats 1200000 in
/-- On overlapping physical balls the two independently solved witnesses have
equal physical center, link label and normal. It suffices to localize support
on the controlled parameters of the receiving horizontal graph. -/
theorem SolvedSimonAnnulus.eqOn_overlap_of_localized
    {σ τ K ε : ℝ} {bounds : ℕ → ℝ → ℝ} (hs : SimonData chart M Φ b σ τ K ε bounds)
    {c c' : Point n} (hc : 0 < c.1) (hc' : 0 < c'.1)
    (hy : c.2 ∈ ball 0 (2*τ)) (hy' : c'.2 ∈ ball 0 (2*τ))
    (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hη : η ≤ δ/64)
    (hK : K*ε ≤ min (R/2) (δ/64)) (hrot : ‖spineRotationCLM (fderiv ℝ Φ c'.2) - 1‖ ≤ 1/32)
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E)
    (u' : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c' E') (hlocal : u'.Localized) :
    let I := physicalAnnularBaseBall c ∩ physicalAnnularBaseBall c'
    EqOn (physicalAnnularGauge c (Φ c.2) u.gauge) (physicalAnnularGauge c' (Φ c'.2) u'.gauge) I ∧
    EqOn (physicalAnnularHeight c u.normal) (physicalAnnularHeight c' u'.normal) I := by
  let a := c'.1⁻¹ • (Φ c.2-Φ c'.2)
  let Y := c'.1⁻¹ • (c.2-c'.2)
  let ratio := c.1/c'.1
  have hRatio : 0 < ratio := div_pos hc hc'
  have hscale : c.1 = c'.1 * ratio := by dsimp [ratio]; field_simp
  have ho : (Φ c.2,c.2) = (Φ c'.2,c'.2) + c'.1 • (a,Y) := by
    apply Prod.ext <;> change _ = _ + c'.1 • (c'.1⁻¹ • _)
    all_goals rw [smul_smul,mul_inv_cancel₀ hc'.ne',one_smul]; abel
  have hΦ : ‖Φ c.2 - Φ c'.2‖ ≤ (δ/64)*‖c.2-c'.2‖ :=
    (convex_ball (0 : Vec n) (2*τ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hs.graph_c1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num))
      (fun z hz => (hs.tilt_bound z hz).trans (hK.trans (min_le_right _ _))) hy' hy
  have hpoint (p : Point n) (hp : p ∈ physicalAnnularBaseBall c ∩ physicalAnnularBaseBall c') :
      physicalAnnularGauge c (Φ c.2) u.gauge p = physicalAnnularGauge c' (Φ c'.2) u'.gauge p ∧
      physicalAnnularHeight c u.normal p = physicalAnnularHeight c' u'.normal p := by
    let e := physicalAnnularCoordinates c p
    let e' := physicalAnnularCoordinates c' p
    have he := physicalAnnularCoordinates_mem_unitBall hc hp.1
    have he' := physicalAnnularCoordinates_mem_unitBall hc' hp.2
    have hframe : e' = (ratio*e.1,Y+ratio•e.2) := physicalAnnularCoordinates_transition c c' p hc.ne'
    have hbase := ball_subset_closedBall.trans (closedBall_subset_unitAnnulusNormalizedBase n)
    have hz := u.solved e (hbase he)
    have hz' := u'.solved e' (hbase he')
    obtain ⟨_,hrat,hysep⟩ := annularOverlap_scale_and_spine hc' hp.1 hp.2
    have hRatio₂ : ratio ≤ 2 := hrat.le.trans (by norm_num)
    have hshift : ‖a‖ ≤ δ/64 := by
      change ‖c'.1⁻¹ • _‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc'.le)]
      have hsep : ‖c.2-c'.2‖ ≤ c'.1 := hysep.le.trans (by linarith only [hc'])
      calc
        _ ≤ c'.1⁻¹ * ((δ/64)*c'.1) :=
          mul_le_mul_of_nonneg_left (hΦ.trans (mul_le_mul_of_nonneg_left hsep (by positivity)))
            (inv_nonneg.mpr hc'.le)
        _ = δ/64 := by field_simp
    have ht := hs.annularTransitionTrial_mem_ball hy hy' hR (hK.trans (min_le_left _ _))
      hc' hp.1 hp.2 hz.trial_le
    obtain ⟨hg,hn⟩ := hz.eq_of_horizontal_lifts (A₀ := a) (Y := Y) hRatio (hframe ▸ hz')
      (ball_subset_closedBall ht) (fun θ s angle hnear _ =>
        horizontal_lift_of_localized_target_graph hsphere u.patch hlocal hc' hRatio hRatio₂ hscale ho
          he (hframe ▸ he') hδ hδ' hη hnear hshift hrot u.small u'.small)
    rw [← hframe] at hg hn
    change (Φ c.2 + c.1 • (u.gauge e).1,(u.gauge e).2) =
        (Φ c'.2 + c'.1 • (u'.gauge e').1,(u'.gauge e').2) ∧
      c.1 • u.normal e = c'.1 • u'.normal e'
    rw [← hg, ← hn, smul_smul, ← hscale]
    exact ⟨Prod.ext (annularTransitionTrial_center Φ c c' hc'.ne' (u.gauge e)).symm rfl,rfl⟩
  exact ⟨fun p hp => (hpoint p hp).1,fun p hp => (hpoint p hp).2⟩

end Schauder.Analyticity
