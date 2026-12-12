import Schauder.Analyticity.Foundations.ModelCone.RegularChartTangentPlane
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse

/-!
# Relative openness of full-rank parametrizations in the regular locus

At a regular support point, projection along a left inverse of a chart
derivative gives local coordinates on the support. Projecting an independent
parametrization of matching dimension yields an invertible derivative there.
-/

namespace Schauder.Analyticity

open Set Filter
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {N D : ℕ} {F : E → Vec D} {p : E} {S : Set (Vec D)}

/-- A full-rank parametrization into a regular support of the same dimension
maps the neighborhood filter onto the relative neighborhood filter. -/
theorem map_nhds_eq_nhdsWithin_of_fullRank (hdim : Module.finrank ℝ E = N)
    (hF : ContDiffAt ℝ 1 F p) (hi : Function.Injective (fderiv ℝ F p))
    (hS : ∀ᶠ x in 𝓝 p, F x ∈ S) (hreg : F p ∈ regularSet N S) :
    map F (𝓝 p) = 𝓝[S] (F p) := by
  obtain ⟨hpS, e, hpT, hsm, hrk⟩ := hreg
  let q := e.symm ⟨F p, hpS⟩
  let g := fun a => (e a).val
  have hq : q ∈ e.source := e.map_target hpT
  have hqeq : g q = F p := congrArg Subtype.val (e.right_inv hpT)
  have hg : ContDiffAt ℝ 1 g q := (hsm 1).contDiffAt (e.open_source.mem_nhds hq)
  let A := fderiv ℝ g q
  obtain ⟨L, hL⟩ : A.HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional (hrk q hq)
  have hid : L.comp A = (ContinuousLinearEquiv.refl ℝ (Vec N)).toContinuousLinearMap :=
    ContinuousLinearMap.ext hL
  have hLg : HasStrictFDerivAt (L ∘ g)
      (ContinuousLinearEquiv.refl ℝ (Vec N)).toContinuousLinearMap q := by
    rw [← hid]
    exact L.hasStrictFDerivAt.comp q (hg.hasStrictFDerivAt_fderiv one_ne_zero)
  let k := hLg.toOpenPartialHomeomorph (L ∘ g)
  have hqk : q ∈ k.source := hLg.mem_toOpenPartialHomeomorph_source
  have hk : InjOn (L ∘ g) k.source := k.injOn
  have hmapg : map g (𝓝 q) = 𝓝[S] (F p) := by
    change map (Subtype.val ∘ e) (𝓝 q) = _
    rw [← Filter.map_map, e.map_nhds_eq hq, map_nhds_subtype_val]
    exact congrArg (nhdsWithin · S) hqeq
  have hrel : g '' k.source ∈ 𝓝[S] (F p) := by
    rw [← hmapg]
    exact image_mem_map (k.open_source.mem_nhds hqk)
  have ht : Tendsto F (𝓝 p) (𝓝[S] (F p)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hF.continuousAt,hS⟩
  have htan := tangentConeAt_eq_range_chartFDeriv e hq hg (hrk q hq)
  change tangentConeAt ℝ S (g q) = range A at htan
  rw [hqeq] at htan
  let B := fderiv ℝ F p
  have hBA (v : E) : B v ∈ range A := by
    rw [← htan]
    have hv : v ∈ tangentConeAt ℝ (F ⁻¹' S) p := by
      rw [tangentConeAt_of_mem_nhds (s := F ⁻¹' S) hS]
      trivial
    exact tangentConeAt_mono (image_preimage_subset F S)
      ((hF.differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hv)
  have hLB : Function.Injective (L.comp B) := by
    intro x y hxy
    obtain ⟨x', hx⟩ := hBA x
    obtain ⟨y', hy⟩ := hBA y
    change L (B x) = L (B y) at hxy
    rw [← hx, ← hy, hL, hL] at hxy
    exact hi (hx.symm.trans ((congrArg A hxy).trans hy))
  have heqdim : Module.finrank ℝ E = Module.finrank ℝ (Vec N) := by simpa [Vec] using hdim
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (L.comp B).toLinearMap) heqdim).mp hLB
  have hLF : HasStrictFDerivAt (L ∘ F) (L.comp B) p :=
    L.hasStrictFDerivAt.comp p (hF.hasStrictFDerivAt_fderiv one_ne_zero)
  apply (map_eq_map_iff_of_injOn (ht hrel) hrel hk.image_of_comp).mp
  rw [Filter.map_map, ← hmapg, Filter.map_map, hLF.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hsurj),
    hLg.map_nhds_eq_of_equiv]
  exact congrArg (𝓝 ·) (congrArg L hqeq.symm)

/-- Every source neighborhood maps to a relative neighborhood of the regular
support point. -/
theorem image_mem_nhdsWithin_of_fullRank (hdim : Module.finrank ℝ E = N)
    (hF : ContDiffAt ℝ 1 F p) (hi : Function.Injective (fderiv ℝ F p))
    (hS : ∀ᶠ x in 𝓝 p, F x ∈ S) (hreg : F p ∈ regularSet N S)
    {U : Set E} (hU : U ∈ 𝓝 p) : F '' U ∈ 𝓝[S] (F p) := by
  rw [← map_nhds_eq_nhdsWithin_of_fullRank hdim hF hi hS hreg]
  exact image_mem_map hU

end Schauder.Analyticity
