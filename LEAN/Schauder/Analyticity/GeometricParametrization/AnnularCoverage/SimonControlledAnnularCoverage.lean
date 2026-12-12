import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessGluedAnnularEstimates

/-! # The inner radial part of the selected Simon graph

The chart bounds apply on the enlarged base annulus. Normality forces any
preimage of the ambient solid to have radius less than two and axial norm
less than two. The part of the graph with radius at most one quarter is
therefore the only part where the chart bounds cannot localize a preimage.
-/

namespace Schauder.Analyticity

open Metric Set
open scoped InnerProductSpace

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The zeroth-order chart estimate holds at each physical base point of the
enlarged annulus. -/
theorem RescaledSimonHeightBounds.norm_le_on_base
    {w : UnitAnnulusPhysicalBase Γ n → Vec d} {bounds : ℕ → ℝ → ℝ} {ε ρ σ : ℝ}
    (hw : RescaledSimonHeightBounds A w bounds ε ρ σ) {p : UnitAnnulusPhysicalBase Γ n}
    (hr : 1 / 4 < p.1) (hr' : p.1 < 4) (hz : ‖p.2.2‖ < 4) :
    ‖w p‖ ≤ bounds 2 (1 / 2) * ε * ρ ^ σ := by
  obtain ⟨r, θ, z⟩ := p
  obtain ⟨i, x, hx, rfl⟩ := (annularChartCover A).covers θ
  simpa only [norm_iteratedFDeriv_zero] using
    (hw 2 le_rfl (1 / 2) (by norm_num) (by norm_num) i).1 0 (by decide) (r, x, z)
      ⟨hr, hr', ball_subset_closedBall hx, hz⟩

/-- A preimage of the ambient solid whose radius is at most one quarter has
large height. The strict lower bound follows from radial normality. -/
theorem RescaledSimonAnnulus.height_sq_gt_of_short_solid_preimage
    {θ : Γ → Vec d} {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ}
    {W : Set (UnitAnnulusPhysicalBase Γ n)} {w : UnitAnnulusPhysicalBase Γ n → Vec d}
    (hw : RescaledSimonAnnulus A θ S Reg ρ E W w) (hρ : 0 < ρ)
    {p : UnitAnnulusPhysicalBase Γ n} (hp : p ∈ W) (hθ : ‖θ p.2.1‖ = 1)
    (hr : p.1 ≤ 1 / 4) (hSolid : ρ • rescaledSimonGraph θ w p ∈ annularSolid ρ) :
    (3 : ℝ) / 16 < ‖w p‖ ^ 2 := by
  have hr₀ := hw.radial_pos p hp
  have hOrth : ⟪θ p.2.1, w p⟫_ℝ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_insert _ _)) (hw.normal p hp)
  have hSq : ‖p.1 • θ p.2.1 + w p‖ ^ 2 = p.1 ^ 2 + ‖w p‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr₀.le, hθ, mul_one,
      real_inner_smul_left, hOrth, mul_zero, mul_zero, add_zero]
  have hlo := hSolid.1
  change ρ / 2 < ‖ρ • (p.1 • θ p.2.1 + w p)‖ at hlo
  rw [norm_smul, Real.norm_of_nonneg hρ.le] at hlo
  have hnorm : (1 : ℝ) / 2 < ‖p.1 • θ p.2.1 + w p‖ :=
    (mul_lt_mul_iff_right₀ hρ).mp (by linarith only [hlo])
  have hloSq := (sq_lt_sq₀ (by norm_num : 0 ≤ (1 : ℝ) / 2) (norm_nonneg _)).mpr hnorm
  have hrSq := (sq_le_sq₀ hr₀.le (by norm_num : 0 ≤ (1 : ℝ) / 4)).mpr hr
  rw [hSq] at hloSq
  linarith only [hloSq, hrSq]

variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
  {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {ε σ τ : ℝ}

/-- Under smallness of the existing jets, controlled coverage is equivalent
to excluding preimages at or below the inner radial boundary on the same
aligned graph. -/
theorem SimonAnnularGraph.coversSolid_iff_preimages_radial_gt_quarter
    {c : Point n} (w : SimonAnnularGraph chart M Φ b bounds ε σ c) (hr : 0 < c.1)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hsmall : bounds 2 (1 / 2) * ε * c.1 ^ σ ≤ 1 / 8) :
    w.CoversSolid ↔ ∀ p ∈ w.domain,
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) w.height p
        ∈ annularSolid c.1 → 1 / 4 < p.1 := by
  let θ := linkDirection (chart.height (b c.2)).val
  have hθ (ξ : Γ) : ‖θ ξ‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right, θ] using
      linkDirection_mem_sphere (chart.height (b c.2)).val ξ (hsphere ξ)
  let graph := fun p => c.1 • rescaledSimonGraph θ w.height p
  constructor
  · intro hcover p hp hSolid
    have hSupport := w.annulus.image_subset ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hEq⟩ := hcover ⟨hSupport, hSolid⟩
    have hqW : q ∈ w.domain := w.annulus.mem_of_unit_bounds hq.1.1 hq.1.2 hq.2.le
    have hEq' : graph q = graph p := hEq
    have hqp : q = p := w.annulus.injOn hqW hp
      ((smul_right_injective (Vec d × Vec n) hr.ne') hEq')
    rw [← hqp]
    exact (by norm_num : (1 : ℝ) / 4 < 1 / 3).trans hq.1.1
  · intro hradial
    apply w.coversSolid_of_height_bound hr hθ
    intro p hp hSolid
    have hup := (w.annulus.radial_bounds_of_scaledGraph_norm hr hθ hp).2
    have hr₂ : p.1 < 2 := hup.trans_lt ((div_lt_iff₀ hr).mpr hSolid.2.1)
    have hz := hSolid.2.2
    change ‖c.1 • p.2.2‖ < 2 * c.1 at hz
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm 2 c.1] at hz
    have hz₂ : ‖p.2.2‖ < 2 := (mul_lt_mul_iff_right₀ hr).mp hz
    exact (w.jets.norm_le_on_base (hradial p hp hSolid)
      (hr₂.trans (by norm_num)) (hz₂.trans (by norm_num))).trans hsmall

/-- Failure of controlled coverage produces a short preimage with a large
height on the selected graph. -/
theorem SimonAnnularGraph.exists_short_solid_preimage_of_not_coversSolid
    {c : Point n} (w : SimonAnnularGraph chart M Φ b bounds ε σ c) (hr : 0 < c.1)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hsmall : bounds 2 (1 / 2) * ε * c.1 ^ σ ≤ 1 / 8)
    (hcover : ¬ w.CoversSolid) :
    ∃ p ∈ w.domain, p.1 ≤ 1 / 4 ∧
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) w.height p
        ∈ annularSolid c.1 ∧ (3 : ℝ) / 16 < ‖w.height p‖ ^ 2 := by
  by_contra hNoWitness
  apply hcover
  apply (w.coversSolid_iff_preimages_radial_gt_quarter hr hsphere hsmall).mpr
  intro p hp hSolid
  by_contra! hShort
  have hUnit : ‖linkDirection (chart.height (b c.2)).val p.2.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      linkDirection_mem_sphere (chart.height (b c.2)).val p.2.1 (hsphere p.2.1)
  exact hNoWitness ⟨p, hp, hShort, hSolid,
    w.annulus.height_sq_gt_of_short_solid_preimage hr hp hUnit hShort hSolid⟩

/-- A radius-independent restriction on the height at short solid preimages
supplies the controlled graphs required for the glued slice. The usual chart
jets supply the height bound everywhere else. -/
theorem hasCoveredSimonAnnuli_of_short_preimage_height_sq_le
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hσ : 0 ≤ σ) (hτ : τ ≤ 16) (hε : 0 ≤ ε)
    (hsmall : max 1 (bounds 2 (1 / 2)) * ε ≤ 1 / 8)
    (hraw : ∀ c : SimonAnnularCenter n τ,
      ∃ w : SimonAnnularGraph chart M Φ b bounds ε σ c.val, ∀ p ∈ w.domain,
        p.1 ≤ 1 / 4 →
        c.val.1 • rescaledSimonGraph (linkDirection (chart.height (b c.val.2)).val) w.height p
          ∈ annularSolid c.val.1 → ‖w.height p‖ ^ 2 ≤ 3 / 16) :
    HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε := by
  intro c
  obtain ⟨w, hheight⟩ := hraw c
  have hr := c.property.1.1
  have hr₁ : c.val.1 ≤ 1 := by linarith only [c.property.1.2, hτ]
  have hE : bounds 2 (1 / 2) * ε * c.val.1 ^ σ ≤ 1 / 8 :=
    calc
      _ ≤ max 1 (bounds 2 (1 / 2)) * ε * c.val.1 ^ σ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hε) (Real.rpow_nonneg hr.le _)
      _ ≤ max 1 (bounds 2 (1 / 2)) * ε :=
        mul_le_of_le_one_right (mul_nonneg (zero_le_one.trans (le_max_left _ _)) hε)
          (Real.rpow_le_one hr.le hr₁ hσ)
      _ ≤ _ := hsmall
  refine ⟨w, (w.coversSolid_iff_preimages_radial_gt_quarter hr hsphere hE).mpr ?_⟩
  intro p hp hSolid
  by_contra! hShort
  have hUnit : ‖linkDirection (chart.height (b c.val.2)).val p.2.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using
      linkDirection_mem_sphere (chart.height (b c.val.2)).val p.2.1 (hsphere p.2.1)
  exact (not_lt_of_ge (hheight p hp hShort hSolid))
    (w.annulus.height_sq_gt_of_short_solid_preimage hr hp hUnit hShort hSolid)

end Schauder.Analyticity
