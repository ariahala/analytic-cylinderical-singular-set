import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderNormalization
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyNormalizedChartJet

/-! The spherical normalization formulas on Hölder fields of chart jets. -/

namespace Schauder.Analyticity

open Filter TauCeti
open scoped InnerProductSpace NNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {d : ℕ}

private def holderInner : HolderSpace α X (Vec d) →L[ℝ]
    HolderSpace α X (Vec d) →L[ℝ] HolderSpace α X ℝ :=
  (innerSL ℝ (E := Vec d)).compHolder₂

private def holderSmul : HolderSpace α X ℝ →L[ℝ]
    HolderSpace α X (Vec d) →L[ℝ] HolderSpace α X (Vec d) :=
  (ContinuousLinearMap.lsmul ℝ ℝ (E := Vec d)).compHolder₂

@[simp] private theorem holderInner_apply (Y G : HolderSpace α X (Vec d)) (x : X) :
    holderInner Y G x = ⟪Y x, G x⟫_ℝ := by
  rw [holderInner, ContinuousLinearMap.compHolder₂_apply]
  exact innerSL_apply_apply ℝ (Y x) (G x)

@[simp] private theorem holderSmul_apply (c : HolderSpace α X ℝ) (Y : HolderSpace α X (Vec d)) (x : X) :
    holderSmul c Y x = c x • Y x := by
  simp [holderSmul]

/-- The first coordinate jet after normalization, as an operation on Hölder
scalar and ambient chart fields. -/
def holderSphericalNormalizationFirstChartJet (c : HolderSpace α X ℝ)
    (Y G : HolderSpace α X (Vec d)) : HolderSpace α X (Vec d) :=
  holderSmul c G - holderSmul (c ^ 3 * holderInner Y G) Y

/-- The mixed second coordinate jet after normalization, as an operation on
Hölder scalar and ambient chart fields. -/
def holderSphericalNormalizationSecondChartJet (c : HolderSpace α X ℝ)
    (Y Gₐ Gᵦ H : HolderSpace α X (Vec d)) : HolderSpace α X (Vec d) :=
  holderSmul c H - holderSmul (c ^ 3 * holderInner Y Gₐ) Gᵦ -
    holderSmul (c ^ 3 * holderInner Y Gᵦ) Gₐ -
    holderSmul (c ^ 3 * (holderInner Y H + holderInner Gₐ Gᵦ)) Y +
    holderSmul (3 * c ^ 5 * holderInner Y Gₐ * holderInner Y Gᵦ) Y

theorem holderSphericalNormalizationFirstChartJet_apply (c : HolderSpace α X ℝ)
    (Y G : HolderSpace α X (Vec d)) (x : X) :
    holderSphericalNormalizationFirstChartJet c Y G x =
      sphericalNormalizationFirstChartJet (c x) (Y x) (G x) := by
  simp [holderSphericalNormalizationFirstChartJet, sphericalNormalizationFirstChartJet]

theorem holderSphericalNormalizationSecondChartJet_apply (c : HolderSpace α X ℝ)
    (Y Gₐ Gᵦ H : HolderSpace α X (Vec d)) (x : X) :
    holderSphericalNormalizationSecondChartJet c Y Gₐ Gᵦ H x =
      sphericalNormalizationSecondChartJet (c x) (Y x) (Gₐ x) (Gᵦ x) (H x) := by
  have h3 : (3 : HolderSpace α X ℝ) x = 3 := HolderSpace.natCast_apply 3 x
  simp [holderSphericalNormalizationSecondChartJet, sphericalNormalizationSecondChartJet, h3]

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}

private theorem analyticAt_holderInner {Y G : E → HolderSpace α X (Vec d)}
    (hY : AnalyticAt ℝ Y z) (hG : AnalyticAt ℝ G z) :
    AnalyticAt ℝ (fun w => holderInner (Y w) (G w)) z :=
  (holderInner.analyticAt_bilinear (Y z, G z)).comp₂ hY hG

private theorem analyticAt_holderSmul {c : E → HolderSpace α X ℝ} {Y : E → HolderSpace α X (Vec d)}
    (hc : AnalyticAt ℝ c z) (hY : AnalyticAt ℝ Y z) :
    AnalyticAt ℝ (fun w => holderSmul (c w) (Y w)) z :=
  (holderSmul.analyticAt_bilinear (c z, Y z)).comp₂ hc hY

/-- Normalizing the first jet is analytic in the Hölder norm when its
scalar and ambient input fields are analytic. -/
theorem analyticAt_holderSphericalNormalizationFirstChartJet
    {c : E → HolderSpace α X ℝ} {Y G : E → HolderSpace α X (Vec d)}
    (hc : AnalyticAt ℝ c z) (hY : AnalyticAt ℝ Y z) (hG : AnalyticAt ℝ G z) :
    AnalyticAt ℝ (fun w => holderSphericalNormalizationFirstChartJet (c w) (Y w) (G w)) z :=
  (analyticAt_holderSmul hc hG).sub
    (analyticAt_holderSmul ((hc.pow 3).mul (analyticAt_holderInner hY hG)) hY)

/-- Normalizing the mixed second jet is analytic in the Hölder norm. -/
theorem analyticAt_holderSphericalNormalizationSecondChartJet
    {c : E → HolderSpace α X ℝ} {Y Gₐ Gᵦ H : E → HolderSpace α X (Vec d)}
    (hc : AnalyticAt ℝ c z) (hY : AnalyticAt ℝ Y z) (hGₐ : AnalyticAt ℝ Gₐ z)
    (hGᵦ : AnalyticAt ℝ Gᵦ z) (hH : AnalyticAt ℝ H z) :
    AnalyticAt ℝ (fun w => holderSphericalNormalizationSecondChartJet (c w) (Y w) (Gₐ w) (Gᵦ w) (H w)) z := by
  have ha := analyticAt_holderInner hY hGₐ
  have hb := analyticAt_holderInner hY hGᵦ
  have ht := (analyticAt_holderInner hY hH).add (analyticAt_holderInner hGₐ hGᵦ)
  have h3 : AnalyticAt ℝ (fun _ : E => (3 : HolderSpace α X ℝ)) z := analyticAt_const
  exact ((((analyticAt_holderSmul hc hH).sub (analyticAt_holderSmul ((hc.pow 3).mul ha) hGᵦ)).sub
    (analyticAt_holderSmul ((hc.pow 3).mul hb) hGₐ)).sub
    (analyticAt_holderSmul ((hc.pow 3).mul ht) hY)).add
    (analyticAt_holderSmul (((h3.mul (hc.pow 5)).mul ha).mul hb) hY)

/-- Analytic Hölder fields of ambient first and second jets give analytic
normalized jets near zero normal height. The radius is computed from the
height using the positive square-root branch at the unit sphere. -/
theorem analyticAt_holderNormalizedNormalGraphJets
    (x₀ : HolderSpace α X (Vec d)) {V Gₐ Gᵦ H : E → HolderSpace α X (Vec d)}
    (hV : AnalyticAt ℝ V z) (hV₀ : V z = 0) (hGₐ : AnalyticAt ℝ Gₐ z)
    (hGᵦ : AnalyticAt ℝ Gᵦ z) (hH : AnalyticAt ℝ H z) :
    AnalyticAt ℝ (fun w => holderSphericalNormalizationFirstChartJet
      (holderNormalGraphScale (V w)) (x₀ + V w) (Gₐ w)) z ∧
    AnalyticAt ℝ (fun w => holderSphericalNormalizationSecondChartJet
      (holderNormalGraphScale (V w)) (x₀ + V w) (Gₐ w) (Gᵦ w) (H w)) z := by
  have hc : AnalyticAt ℝ (fun w => holderNormalGraphScale (V w)) z :=
    analyticAt_holderNormalGraphScale_zero.comp_of_eq hV hV₀
  have hY : AnalyticAt ℝ (fun w => x₀ + V w) z := analyticAt_const.add hV
  exact ⟨analyticAt_holderSphericalNormalizationFirstChartJet hc hY hGₐ,
    analyticAt_holderSphericalNormalizationSecondChartJet hc hY hGₐ hGᵦ hH⟩

end Analytic

/-- On each spherical normal fiber, the analytic scale agrees with the
inverse radius of the ambient displaced point. -/
theorem eventually_holderNormalGraphScale_apply_eq_inv_norm
    (x₀ : HolderSpace α X (Vec d)) (hUnit : ∀ x, ‖x₀ x‖ = 1) :
    ∀ᶠ V : HolderSpace α X (Vec d) in 𝓝 0, ∀ x,
      ⟪x₀ x, V x⟫_ℝ = 0 → holderNormalGraphScale V x = ‖x₀ x + V x‖⁻¹ := by
  filter_upwards [eventually_holderNormalGraphScale_apply (α := α) (X := X) (d := d)] with V hV
  intro x hx
  have heq : ‖x₀ x + V x‖ ^ 2 = 1 + ⟪V x, V x⟫_ℝ := by
    simp only [norm_add_sq_real, hUnit x, hx, one_pow, mul_zero, add_zero, real_inner_self_eq_norm_sq]
  rw [hV x, ← heq, Real.sqrt_sq (norm_nonneg _)]

end

end Schauder.Analyticity
