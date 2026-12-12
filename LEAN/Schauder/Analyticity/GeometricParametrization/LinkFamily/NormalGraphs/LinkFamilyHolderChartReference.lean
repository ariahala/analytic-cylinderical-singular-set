import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.Holder.Normed

/-! # Reference coefficients on a compact link subchart

The position, first and second coordinate derivatives and the original normal
projector define bounded Hölder fields on every compact convex subset of a
smooth link chart. These are the reference fields of the projected curvature
map on chart heights. -/

namespace Schauder.Analyticity

open TauCeti Set
open scoped NNReal BoundedContinuousFunction

variable {l d : ℕ} {Γ : Set (Vec d)} {α : ℝ≥0}

private theorem exists_holderRestriction {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Set (Vec l)} (hK : IsCompact K) (hconv : Convex ℝ K) (hα : α ≤ 1)
    (f : Vec l → F) (hf : ContDiffOn ℝ 1 f K) :
    ∃ g : HolderSpace α K F, ∀ p : K, g p = f p := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C, hC⟩ := hf.exists_holderOnWith hconv hK hα
  let g : K →ᵇ F := BoundedContinuousFunction.mkOfCompact
    ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf.continuousOn⟩
  exact ⟨HolderSpace.ofBoundedContinuousFunction g hC.holderWith.memHolder, fun _ => rfl⟩

/-- The four coefficient fields of the original spherical chart are available
for every Hölder exponent at most one on each compact convex subchart. -/
theorem exists_holderReferenceChartFields (A : LinkAtlas l Γ) (i : Fin A.count)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {K : Set (Vec l)} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hsource : K ⊆ (A.param i).source) (hα : α ≤ 1) :
    ∃ (P₀ : HolderSpace α K (Vec d →L[ℝ] Vec d)) (x₀ : HolderSpace α K (Vec d))
      (G₀ : Fin l → HolderSpace α K (Vec d))
      (H₀ : Fin l → Fin l → HolderSpace α K (Vec d)),
      (∀ p, P₀ p = (sphericalNormalFiber Γ (A.param i p)).starProjection) ∧
      (∀ p, x₀ p = (A.param i p).val) ∧
      (∀ a p, G₀ a p = linkChartVector (A.param i) a p) ∧
      (∀ a b p, H₀ a b p = chartPartial a (linkChartVector (A.param i) b) p) := by
  obtain ⟨P₀, hP₀⟩ := exists_holderRestriction hK hconv hα _
    (fun p hp => (A.contDiffAt_sphericalNormalProjection hsphere (hsource hp) 1).contDiffWithinAt)
  obtain ⟨x₀, hx₀⟩ := exists_holderRestriction hK hconv hα _
    ((A.smooth_param i 1).mono hsource)
  have hG (a : Fin l) := exists_holderRestriction hK hconv hα _
    (fun p hp => (A.contDiffAt_linkChartVector (hsource hp) 1 a).contDiffWithinAt)
  have hH (a b : Fin l) := exists_holderRestriction hK hconv hα (chartPartial a (linkChartVector (A.param i) b))
    (fun p hp => (((A.contDiffAt_linkChartVector (hsource hp) 2 b).fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := EuclideanSpace.single a 1))).contDiffWithinAt)
  choose G₀ hG₀ using hG
  choose H₀ hH₀ using hH
  exact ⟨P₀, x₀, G₀, H₀, hP₀, hx₀, hG₀, hH₀⟩

end Schauder.Analyticity
