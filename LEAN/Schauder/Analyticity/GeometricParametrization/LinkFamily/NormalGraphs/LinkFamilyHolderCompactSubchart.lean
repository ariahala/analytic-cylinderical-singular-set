import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderChartReference
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderGeometricCurvature

/-! # Projected geometric curvature on a compact spherical subchart -/

namespace Schauder.Analyticity

open Set TauCeti
open scoped NNReal Topology InnerProductSpace

variable {d l : ℕ} {Γ : Set (Vec d)} {α : ℝ≥0}

/-- On a compact convex subchart, the original spherical atlas determines an
analytic curvature map on the chart height space. On small heights representing
embedded regular normal graphs, its values are the projected geometric curvature. -/
theorem exists_analyticAt_geometricCurvature_on_compact_subchart
    (A : LinkAtlas l Γ) (i : Fin A.count) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {Ω : TopologicalSpace.Opens (Vec l)} (hΩ : Convex ℝ (Ω : Set (Vec l)))
    {K : Set (Vec l)} (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    (hsub : K ⊆ Ω) (hsource : K ⊆ (A.param i).source) (hα : α ≤ 1) (hα₀ : 0 < α) :
    ∃ F : CkHolderSpaceOn 2 α Ω (Vec d) → HolderSpace α K (Vec d),
      AnalyticAt ℝ F 0 ∧
      ∀ᶠ V : CkHolderSpaceOn 2 α Ω (Vec d) in 𝓝 0, ∀ v : NormalSection Γ,
        (∀ q : Ω, (v (A.param i q)).val = V q) → Topology.IsEmbedding (linkDirection v) →
        (∀ p : K, Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A v i q).val) p)) →
        ∀ p : K, F V p = (projectedLinkMeanCurvatureInChart A v i p).val := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := hne.to_subtype
  let ι : K → Ω := fun p => ⟨p.val, hsub p.property⟩
  have hι : LipschitzWith 1 ι := (show Isometry ι from fun _ _ => rfl).lipschitzWith
  obtain ⟨P₀, x₀, G₀, H₀, hP, hx, hG, hH⟩ :=
    exists_holderReferenceChartFields A i hsphere hK hconv hsource hα
  refine ⟨projectedChartMeanCurvatureOfCkHolderHeight hΩ hα ι hι P₀ x₀ G₀ H₀, ?_,
    eventually_projectedChartMeanCurvatureOfCkHolderHeight_eq_projectedLinkMeanCurvatureInChart
      A i hsphere hΩ hα hα₀ ι hι (fun p => hsource p.property) P₀ x₀ G₀ H₀ hP hx hG hH⟩
  have hT (p : K) (a : Fin l) :
      holderSphericalNormalizationFirstChartJet 1 x₀ (G₀ a) p = linkChartVector (A.param i) a p := by
    rw [holderSphericalNormalizationFirstChartJet_apply, hx, hG]
    have ho : ⟪(A.param i p).val, linkChartVector (A.param i) a p⟫_ℝ = 0 :=
      A.inner_chartDerivative_radial_eq_zero hsphere (hsource p.property) (EuclideanSpace.single a 1)
    change sphericalNormalizationFirstChartJet 1 _ _ = _
    rw [sphericalNormalizationFirstChartJet, one_smul, one_pow, one_mul]
    rw [ho, zero_smul, sub_zero]
  have hframe (p : K) : LinearIndependent ℝ
      (Fin.cons ((A.param i p).val) (fun a => linkChartVector (A.param i) a p) :
        Fin (l + 1) → Vec d) :=
    linearIndependent_sphericalChartFrame (f := fun q : Vec l => (A.param i q).val) (p := p.val)
      (fun q => hsphere (A.param i q))
      (((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds
        (hsource p.property))).differentiableAt one_ne_zero)
      (A.regular_param i p (hsource p.property))
  apply analyticAt_projectedChartMeanCurvatureOfCkHolderHeight_zero hΩ hα hα₀ ι hι
  · intro p
    simpa only [hT] using Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
      (linearIndependent_finCons.mp (hframe p)).1
  · intro p
    simpa only [hT, hx] using Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hframe p)

end Schauder.Analyticity
