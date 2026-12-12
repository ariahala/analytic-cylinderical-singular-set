import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphAbsorption
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyMinimalGraphJacobiRemainder

/-! # Absorbing the nonlinear error on a finite cover of the link -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped NNReal Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- For smooth heights satisfying the geometric minimal graph equation, the enlarged-chart
`C²` bound controls the global `C^{2,α}` height norm with uniform constants. -/
def HasC2MinimalGraphHolderEstimate (C : AnnularChartCover A) (hα : α ≤ 1) : Prop :=
  ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
    ∀ (v : SmoothNormalSection A) (η : ℝ), isC2MinimalLinkGraph A v.val → 0 < η → η < δ →
      (∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun q => (v.val (A.param (C.index j) q)).val) p‖ < η) →
      ‖smoothLinkHolderHeight C hα v‖ ≤ K * η

/-- Finitely many strictly positive chart radii admit a common positive lower bound,
including for an empty cover. -/
private theorem exists_common_chart_radius {ι : Type*} [Finite ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ < r i := by
  have he : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, t < r i :=
    eventually_all.mpr fun i => gt_mem_nhds (hr i)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp he
  refine ⟨ρ / 2, half_pos hρ, hball _ ?_⟩
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
  exact half_lt_self hρ

/-- Absorb a relative linearization error using the estimate on the complementary
space and the separately controlled kernel coordinate. -/
private theorem absorb_relative_error {p q k η x y z : ℝ} (hk : 0 < k)
    (hq : 0 ≤ q) (hη : 0 ≤ η) (hx : 0 ≤ x)
    (hy : y ≤ p * (4 * η)) (hz : z ≤ q * ((1 / (2 * (k * q + 1))) * x))
    (ha : x ≤ k * (y + z)) : x ≤ (8 * k * (p + 1)) * η := by
  have hden : 0 < 2 * (k * q + 1) := by positivity
  have hhalf : k * q / (2 * (k * q + 1)) ≤ 1 / 2 := by
    apply (div_le_iff₀ hden).2
    linarith
  have hsmall := mul_le_mul_of_nonneg_right hhalf hx
  have hh := ha.trans (mul_le_mul_of_nonneg_left (add_le_add hy hz) hk.le)
  have he : k * (p * (4 * η) + q * (1 / (2 * (k * q + 1)) * x)) =
      4 * k * p * η + (k * q / (2 * (k * q + 1))) * x := by ring
  rw [he] at hh
  nlinarith [mul_nonneg hk.le hη]

private theorem exists_clm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖L x‖ ≤ B * ‖x‖ :=
  ⟨‖L‖, norm_nonneg _, L.le_opNorm⟩

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

set_option cleanup.letToHave false in
private theorem exists_height_bound_of_small_jacobi_norm
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1)
    {k : ℕ} (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    (hlinear : ∃ K : ℝ, 0 < K ∧ ∀ V : linkNormalHolderHeightSpace C α,
      ‖V‖ ≤ K * (‖holderHeightDegreeOneL C hα k V‖ +
        ‖holderCurvatureComplementL C hsphere hα k (fderiv ℝ M 0 V)‖)) :
    ∃ K c : ℝ, 0 < K ∧ 0 < c ∧ ∀ (V : linkNormalHolderHeightSpace C α) (η : ℝ),
      0 ≤ η → ‖holderHeightToCurvatureL C hα V‖ ≤ 4 * η →
      ‖fderiv ℝ M 0 V‖ ≤ c * ‖V‖ → ‖V‖ ≤ K * η := by
  let K := hlinear.choose
  have hK : 0 < K := hlinear.choose_spec.1
  have hlin := hlinear.choose_spec.2
  let P := holderCurvatureDegreeOneL C α k
  let Q := holderCurvatureComplementL C hsphere hα k
  have hQB := exists_clm_bound (E := ↥(linkNormalHolderCurvatureSpace C α))
    (F := ↥(holderCurvatureDegreeOneL C α k).ker) Q
  let q := hQB.choose
  have hq : 0 ≤ q := hQB.choose_spec.1
  have hQb := hQB.choose_spec.2
  let c := 1 / (2 * (K * q + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨8 * K * (‖P‖ + 1), c, by positivity, hc, ?_⟩
  intro V η hη hvalue hJ
  have hcoord : ‖holderHeightDegreeOneL C hα k V‖ ≤ ‖P‖ * (4 * η) := by
    rw [← holderCurvatureDegreeOneL_heightToCurvature]
    exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      hvalue (norm_nonneg P))
  have hQ := (hQb (fderiv ℝ M 0 V)).trans (mul_le_mul_of_nonneg_left hJ hq)
  exact absorb_relative_error hK hq hη
    (norm_nonneg V) hcoord hQ (hlin V)

set_option cleanup.letToHave false in
/-- Once a geometric C² competitor is represented in the Hölder height space,
the complementary linear estimate absorbs the nonlinear Jacobi error. Both
constants precede the section and its representative. -/
theorem exists_represented_minimalGraph_holder_bound_of_complementary_bijective
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1)
    (hα₀ : 0 < α) {k : ℕ} (hk : k = l + 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (hbij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M)) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
      ∀ (v : NormalSection Γ) (V : linkNormalHolderHeightSpace C α) (η : ℝ),
        isC2MinimalLinkGraph A v →
        (∀ j (p : C.heightChartOpens j), V.val j p = (v (A.param (C.index j) p)).val) →
        0 < η → η < δ →
        (∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
          ‖iteratedFDeriv ℝ (m : ℕ) (fun q => (v (A.param (C.index j) q)).val) p‖ < η) →
        ‖V‖ ≤ K * η := by
  have hlinear := exists_holderHeight_norm_le_normalization_add_jacobi
    C hsphere hα hk M hε hM hGeo hbij
  have bound := exists_height_bound_of_small_jacobi_norm C hsphere hα (k := k) M hlinear
  let K := bound.choose
  have coeff := bound.choose_spec
  let c := coeff.choose
  have hc : 0 < c := coeff.choose_spec.2.1
  have chart := exists_isC2MinimalLinkGraph_represented_chart_jacobi_bound
    C hsphere hα hα₀ M hε hM hM₀ hGeo hc
  let r (j : Fin C.count) := (chart j).choose
  have hr (j : Fin C.count) : 0 < r j := (chart j).choose_spec.1
  obtain ⟨δ, hδ, hδr⟩ := exists_common_chart_radius r hr
  refine ⟨K, δ, coeff.choose_spec.1, hδ, ?_⟩
  intro v V η hv hrep hη hηδ hsmall
  apply coeff.choose_spec.2.2 V η hη.le
  · exact norm_holderHeightToCurvatureL_represented_le C hα v V hrep hη.le hsmall
  · change ‖(fderiv ℝ M 0 V).val‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hc.le (norm_nonneg V))).2
    exact fun j => (chart j).choose_spec.2 v V η hv hrep hη (hηδ.trans (hδr j)) hsmall

/-- A complementary Hölder inverse upgrades chartwise `C²` control to the global Hölder
height estimate for smooth sections whose spherical graphs are geometrically minimal. -/
theorem hasC2MinimalGraphHolderEstimate_of_complementary_bijective
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1)
    (hα₀ : 0 < α) {k : ℕ} (hk : k = l + 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (hbij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M)) :
    HasC2MinimalGraphHolderEstimate C hα := by
  obtain ⟨K, δ, hK, hδ, h⟩ := exists_represented_minimalGraph_holder_bound_of_complementary_bijective
    C hsphere hα hα₀ hk M hε hM hM₀ hGeo hbij
  exact ⟨K, δ, hK, hδ, fun v η hv =>
    h v.val (smoothLinkHolderHeight C hα v) η hv (smoothLinkHolderHeight_apply C hα v)⟩

/-- On a minimal reference link, a complementary Hölder inverse suffices to upgrade
small smooth minimal graphs from chartwise `C²` control to the global Hölder height norm. -/
theorem hasMinimalGraphHolderEstimate_of_complementary_bijective
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1)
    (hα₀ : 0 < α) {k : ℕ} (hk : k = l + 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (hbij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα k M)) :
    HasMinimalGraphHolderEstimate C hα := by
  have bound := hasC2MinimalGraphHolderEstimate_of_complementary_bijective
    C hsphere hα hα₀ hk M hε hM hM₀ hGeo hbij
  have radius := Exists.choose_spec bound
  have estimate := radius.choose_spec
  exact ⟨Exists.choose bound, radius.choose, estimate.1, estimate.2.1, fun v η hv =>
    estimate.2.2 v η (isC2MinimalLinkGraph_of_isMinimalLinkGraph A v hv)⟩

end Schauder.Analyticity
