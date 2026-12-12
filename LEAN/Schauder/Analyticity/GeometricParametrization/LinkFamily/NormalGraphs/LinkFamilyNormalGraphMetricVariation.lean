import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyInverseMetricVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMetricVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

namespace Schauder.Analyticity

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem linkChartVector_normalGraph_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (p : Vec l) (a : Fin l) :
    linkChartVector (linkNormalGraphChart A 0 i) a p = linkChartVector (A.param i) a p := by
  have h : (fun q => (linkNormalGraphChart A 0 i q).val) = fun q => (A.param i q).val := by
    funext q
    change linkDirection (0 : NormalSection Γ) (A.param i q) = (A.param i q).val
    simp [linkDirection, hsphere (A.param i q)]
  simp only [linkChartVector, h]

/-- The first variation of the induced metric along a normalized normal graph. -/
theorem hasDerivAt_linkNormalGraphChart_metric_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    HasDerivAt (fun t : ℝ => linkChartMetric (linkNormalGraphChart A (t • v.val) i) p a b)
      (-2 * ⟪(v.val (A.param i p)).val, linkSecondFormCoordChart (A.param i) a b p⟫_ℝ)
      0 := by
  apply A.hasDerivAt_gram_apply_of_normalChartVariation v hp
    (fun t a => linkChartVector (linkNormalGraphChart A (t • v.val) i) a p) _ _ a b
  · intro j
    rw [zero_smul, linkChartVector_normalGraph_zero A hsphere]
  · exact hasDerivAt_linkNormalGraphChart_vector_zero A hsphere v i hp

/-- The inverse chart metric has derivative `-g⁻¹ g' g⁻¹` at zero height,
where `g'` is the second fundamental form paired with the normal speed. -/
theorem hasDerivAt_linkNormalGraphChart_inverseMetric_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    let g := linkChartMetric (A.param i) p
    let g' : Matrix (Fin l) (Fin l) ℝ :=
      fun j k => -2 * ⟪(v.val (A.param i p)).val, linkSecondFormCoordChart (A.param i) j k p⟫_ℝ
    HasDerivAt (fun t : ℝ => (linkChartMetric (linkNormalGraphChart A (t • v.val) i) p)⁻¹ a b)
      ((-(g⁻¹ * g' * g⁻¹)) a b) 0 := by
  intro g g'
  let M (t : ℝ) := linkChartMetric (linkNormalGraphChart A (t • v.val) i) p
  have hbase : M 0 = g := by
    change linkChartMetric (linkNormalGraphChart A (0 • v.val) i) p = linkChartMetric (A.param i) p
    rw [zero_smul]
    ext j k
    change ⟪linkChartVector (linkNormalGraphChart A 0 i) j p,
      linkChartVector (linkNormalGraphChart A 0 i) k p⟫_ℝ =
      ⟪linkChartVector (A.param i) j p, linkChartVector (A.param i) k p⟫_ℝ
    rw [linkChartVector_normalGraph_zero A hsphere, linkChartVector_normalGraph_zero A hsphere]
  have hdet : (M 0).det ≠ 0 := by
    rw [hbase]
    exact (A.posDef_chartMetric hp).det_pos.ne'
  have h := hasDerivAt_inverseMatrix_apply_of_entries (M := M) (M' := g')
    (hasDerivAt_linkNormalGraphChart_metric_zero A hsphere v i hp) hdet a b
  simpa only [hbase] using h

end Schauder.Analyticity
