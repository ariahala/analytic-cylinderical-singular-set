import Schauder.Analyticity.Foundations.ModelCone.RegularChartTangentPlane

/-! # The tangent plane of a full-rank parametrization in the regular support -/

namespace Schauder.Analyticity

open Set Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {N D : ℕ} {F : E → Vec D} {p : E} {S : Set (Vec D)}

/-- At a regular support point, any independent full-rank parametrization of
the same dimension has derivative range equal to the actual tangent cone. -/
theorem tangentConeAt_eq_range_of_regularImmersion (hdim : Module.finrank ℝ E = N)
    (hF : DifferentiableAt ℝ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hS : ∀ᶠ x in 𝓝 p, F x ∈ S) (hreg : F p ∈ regularSet N S) :
    tangentConeAt ℝ S (F p) = Set.range (fderiv ℝ F p) := by
  obtain ⟨hpS,e,hpt,hsm,hrk⟩ := hreg
  let q := e.symm ⟨F p,hpS⟩
  have hq : q ∈ e.source := e.map_target hpt
  let L := fderiv ℝ (fun a => (e a).val) q
  let T := fderiv ℝ F p
  have heq := tangentConeAt_eq_range_chartFDeriv e hq
    ((hsm 1).contDiffAt (e.open_source.mem_nhds hq)) (hrk q hq)
  change tangentConeAt ℝ S (e q).val = Set.range L at heq
  rw [show (e q).val = F p from congrArg Subtype.val (e.right_inv hpt)] at heq
  have hsub : T.range ≤ L.range := by
    rintro y ⟨w,rfl⟩
    change T w ∈ Set.range L
    rw [← heq]
    have hw : w ∈ tangentConeAt ℝ (F ⁻¹' S) p := by
      rw [tangentConeAt_of_mem_nhds (s := F ⁻¹' S) hS]
      trivial
    exact tangentConeAt_mono (image_preimage_subset F S)
      (hF.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hw)
  have hdim' : Module.finrank ℝ T.range = Module.finrank ℝ L.range := by
    rw [LinearMap.finrank_range_of_inj (f := T.toLinearMap) hi,
      LinearMap.finrank_range_of_inj (f := L.toLinearMap) (hrk q hq)]
    simpa [Vec] using hdim
  exact heq.trans (congrArg (fun W : Submodule ℝ (Vec D) => (W : Set (Vec D)))
    (Submodule.eq_of_le_of_finrank_eq hsub hdim').symm)

/-- The plane used by the stationary varifold is the orthogonal projection onto
the range of this parametrization's derivative. -/
theorem tangentProjection_eq_starProjection_of_regularImmersion (hdim : Module.finrank ℝ E = N)
    (hF : DifferentiableAt ℝ F p) (hi : Function.Injective (fderiv ℝ F p))
    (hS : ∀ᶠ x in 𝓝 p, F x ∈ S) (hreg : F p ∈ regularSet N S) :
    tangentProjection S (F p) = (fderiv ℝ F p).range.starProjection := by
  apply congrArg (fun W : Submodule ℝ (Vec D) => W.starProjection)
  rw [tangentConeAt_eq_range_of_regularImmersion hdim hF hi hS hreg]
  exact Submodule.span_eq (p := (fderiv ℝ F p).range)

end Schauder.Analyticity
