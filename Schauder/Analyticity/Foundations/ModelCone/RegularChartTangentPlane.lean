import Schauder.Analyticity.Foundations.ModelCone.Varifold
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The tangent plane of a regular Euclidean chart

An injective differential controls radial parameter increments near a given
chart point. Projection perpendicular to its range consequently has derivative
zero even when measured in ambient distances along the set.
-/

namespace Schauder.Analyticity

open Asymptotics Filter Set
open scoped Topology

variable {N D : ℕ} {S : Set (Vec D)}

/-- The tangent cone of an embedded set at a regular chart point is exactly
the range of the chart derivative. Pointwise differentiability suffices
because the chart is a local homeomorphism onto the set. -/
theorem tangentConeAt_eq_range_chartFDeriv_of_differentiable
    (e : OpenPartialHomeomorph (Vec N) S) {p : Vec N} (hp : p ∈ e.source)
    (hf : DifferentiableAt ℝ (fun a => (e a).val) p)
    (hi : Function.Injective (fderiv ℝ (fun a => (e a).val) p)) :
    tangentConeAt ℝ S (e p).val = Set.range (fderiv ℝ (fun a => (e a).val) p) := by
  let f := fun a => (e a).val
  let L := fderiv ℝ f p
  let T := L.range
  let Q := ContinuousLinearMap.id ℝ (Vec D) - T.starProjection
  have hF : HasFDerivAt f L p := hf.hasFDerivAt
  have hQL : Q.comp L = 0 := by
    apply ContinuousLinearMap.ext
    intro w
    change L w - T.starProjection (L w) = 0
    rw [T.starProjection_eq_self_iff.mpr (show L w ∈ T from ⟨w,rfl⟩),sub_self]
  have hind : Topology.IsInducing L :=
    (LinearMap.isClosedEmbedding_of_injective (f := L.toLinearMap) (LinearMap.ker_eq_bot.mpr hi)).isEmbedding.isInducing
  have hmap : Filter.map f (𝓝 p) = 𝓝[S] (f p) := by
    change Filter.map (Subtype.val ∘ e) (𝓝 p) = _
    rw [← Filter.map_map, e.map_nhds_eq hp, map_nhds_subtype_val]
  have hd : HasFDerivAt (𝕜 := ℝ) (Q ∘ f) 0 p := by
    rw [← hQL]
    exact Q.hasFDerivAt.comp p hF
  have hFlat : HasFDerivWithinAt (𝕜 := ℝ) Q 0 S (f p) := by
    rw [hasFDerivWithinAt_iff_isLittleO, ← hmap, isLittleO_map]
    simpa only [Function.comp_def,zero_apply,sub_zero] using
      hd.isLittleO.trans_isBigO (hF.isTheta_sub hind).2
  refine Set.Subset.antisymm ?_ ?_
  · intro w hw
    have he := Q.hasFDerivAt.hasFDerivWithinAt.unique_on hFlat hw
    change w - T.starProjection w = 0 at he
    exact T.starProjection_eq_self_iff.mp (sub_eq_zero.mp he).symm
  · rintro _ ⟨v,rfl⟩
    have hAll : v ∈ tangentConeAt ℝ (univ : Set (Vec N)) p := by rw [tangentConeAt_univ]; trivial
    have hSub : f '' (univ : Set (Vec N)) ⊆ S := by
      rintro _ ⟨x,_,rfl⟩
      exact (e x).property
    exact tangentConeAt_mono hSub (hF.hasFDerivWithinAt.mapsTo_tangent_cone hAll)

/-- Tangent cone identification for a `C¹` regular chart. -/
theorem tangentConeAt_eq_range_chartFDeriv (e : OpenPartialHomeomorph (Vec N) S)
    {p : Vec N} (hp : p ∈ e.source) (hf : ContDiffAt ℝ 1 (fun a => (e a).val) p)
    (hi : Function.Injective (fderiv ℝ (fun a => (e a).val) p)) :
    tangentConeAt ℝ S (e p).val = Set.range (fderiv ℝ (fun a => (e a).val) p) :=
  tangentConeAt_eq_range_chartFDeriv_of_differentiable e hp (hf.differentiableAt one_ne_zero) hi

/-- The ambient plane matrix in the multiplicity-one surface varifold is
the orthogonal projection onto the derivative range of the actual chart. -/
theorem tangentProjection_eq_chartFDeriv_starProjection (e : OpenPartialHomeomorph (Vec N) S)
    {p : Vec N} (hp : p ∈ e.source) (hf : ContDiffAt ℝ 1 (fun a => (e a).val) p)
    (hi : Function.Injective (fderiv ℝ (fun a => (e a).val) p)) :
    tangentProjection S (e p).val = (fderiv ℝ (fun a => (e a).val) p).range.starProjection := by
  apply congrArg (fun T : Submodule ℝ (Vec D) => T.starProjection)
  rw [tangentConeAt_eq_range_chartFDeriv e hp hf hi]
  exact Submodule.span_eq (p := (fderiv ℝ (fun a => (e a).val) p).range)

end Schauder.Analyticity
