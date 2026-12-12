import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazzi
import Schauder.Geometry.Link.Jets.LinkSmoothNormalDerivativeTangentPairing

/-!
# First variation of the induced metric

The tangent-vector variation of a normal motion is determined by the
ordinary chart derivative of the normal speed. Its Gram variation is
the signed second fundamental form pairing in the linearization of
`app:eq:link-mean-curvature-map`.
-/

namespace Schauder

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem LinkAtlas.inner_chartPartial_normal_chartVector_eq_neg_secondForm
    (A : LinkAtlas l Γ) (u : SmoothNormalSection A) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a b : Fin l) :
    let x := A.param i
    let f (q : Vec l) := (u.val (x q)).val
    ⟪chartPartial a f p, linkChartVector x b p⟫_ℝ =
      -⟪f p, linkSecondFormCoordChart x a b p⟫_ℝ := by
  intro x f
  have h := A.inner_chartPartial_smoothNormalSection_chartVector u i p hp a b
  have hfix : (sphericalNormalFiber Γ (x p)).starProjection (f p) = f p :=
    Submodule.starProjection_eq_self_iff.mpr (u.val (x p)).property
  have hpair := (sphericalNormalFiber Γ (x p)).inner_starProjection_left_eq_right
    (f p) (chartPartial a (linkChartVector x b) p)
  rw [hfix] at hpair
  exact h.trans (congrArg Neg.neg hpair)

/-- An evolving tangent frame with the chart derivatives of a normal speed
as its velocities has metric derivative `-2⟪u,B_ab⟫`. -/
theorem LinkAtlas.hasDerivAt_gram_apply_of_normalChartVariation
    (A : LinkAtlas l Γ) (u : SmoothNormalSection A) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (V : ℝ → Fin l → Vec d)
    (hV₀ : ∀ a, V 0 a = linkChartVector (A.param i) a p)
    (hV : ∀ a, HasDerivAt (fun t => V t a)
      (chartPartial a (fun q => (u.val (A.param i q)).val) p) 0)
    (a b : Fin l) :
    HasDerivAt (fun t => Matrix.gram ℝ (V t) a b)
      (-2 * ⟪(u.val (A.param i p)).val, linkSecondFormCoordChart (A.param i) a b p⟫_ℝ) 0 := by
  let x := A.param i
  let f (q : Vec l) := (u.val (x q)).val
  have hB : linkSecondFormCoordChart x b a p = linkSecondFormCoordChart x a b p := by
    unfold linkSecondFormCoordChart
    rw [A.chartPartial_linkChartVector_symm hp b a]
  have h := HasDerivAt.inner ℝ (hV a) (hV b)
  have hVel :
      ⟪V 0 a, chartPartial b f p⟫_ℝ + ⟪chartPartial a f p, V 0 b⟫_ℝ =
        -2 * ⟪f p, linkSecondFormCoordChart x a b p⟫_ℝ := by
    have hba := A.inner_chartPartial_normal_chartVector_eq_neg_secondForm u hp b a
    have hab := A.inner_chartPartial_normal_chartVector_eq_neg_secondForm u hp a b
    change ⟪chartPartial b f p, linkChartVector x a p⟫_ℝ =
      -⟪f p, linkSecondFormCoordChart x b a p⟫_ℝ at hba
    change ⟪chartPartial a f p, linkChartVector x b p⟫_ℝ =
      -⟪f p, linkSecondFormCoordChart x a b p⟫_ℝ at hab
    rw [hV₀ a, hV₀ b]
    change ⟪linkChartVector x a p, chartPartial b f p⟫_ℝ +
      ⟪chartPartial a f p, linkChartVector x b p⟫_ℝ = _
    rw [← real_inner_comm (linkChartVector x a p) (chartPartial b f p), hba, hab, hB]
    ring
  change HasDerivAt (fun t => Matrix.gram ℝ (V t) a b)
    (⟪V 0 a, chartPartial b f p⟫_ℝ + ⟪chartPartial a f p, V 0 b⟫_ℝ) 0 at h
  rwa [hVel] at h

end Schauder
