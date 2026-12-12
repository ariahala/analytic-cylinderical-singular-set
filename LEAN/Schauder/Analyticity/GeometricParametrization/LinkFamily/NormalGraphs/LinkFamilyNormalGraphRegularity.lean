import Mathlib.Analysis.Normed.Module.FiniteDimension
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

/-!
# Local regularity of spherical normal graphs

The angular differential of a small spherical normal graph stays injective
near each regular base chart point.
-/

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Near a zero height and a point of the original chart source, the
ambient graph chart is `C²` and has injective differential in the chart variables. -/
theorem eventually_contDiffAt_injective_fderiv_linkNormalGraphChart (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) :
    ∀ᶠ z : ℝ × Vec l in 𝓝 (0, p),
      ContDiffAt ℝ 2 (fun q => (linkNormalGraphChart A (z.1 • u.val) i q).val) z.2 ∧
      Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A (z.1 • u.val) i q).val) z.2) := by
  let F (z : ℝ × Vec l) := (linkNormalGraphChart A (z.1 • u.val) i z.2).val
  let J := ContinuousLinearMap.inr ℝ ℝ (Vec l)
  let D (z : ℝ × Vec l) : Vec l →L[ℝ] Vec d := (fderiv ℝ F z).comp J
  have hF : ContDiffAt ℝ 2 F ((0 : ℝ), p) :=
    contDiffAt_linkNormalGraphChart_variation A hsphere u i hp 2
  have hrestrict (z : ℝ × Vec l) (hz : DifferentiableAt ℝ F z) :
      fderiv ℝ (fun q => F (z.1, q)) z.2 = D z := by
    have hDz : HasFDerivAt F (fderiv ℝ F z) (z.1, z.2) := hz.hasFDerivAt
    have hcomp := hDz.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    exact hcomp.fderiv
  have hD : ContinuousAt D ((0 : ℝ), p) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_comp continuousAt_const
  have hbase : (fun q : Vec l => F (0, q)) = fun q => ((A.param i) q).val := by
    funext q
    change linkDirection (0 • u.val) (A.param i q) = (A.param i q).val
    rw [zero_smul]
    simp [linkDirection, hsphere (A.param i q)]
  have hinj : D (0, p) ∈ {L : Vec l →L[ℝ] Vec d | Function.Injective L} := by
    change Function.Injective (D (0, p))
    rw [← hrestrict (0, p) (hF.differentiableAt (by simp)), hbase]
    exact A.regular_param i p hp
  have hinjNear : ∀ᶠ z in 𝓝 ((0 : ℝ), p), Function.Injective (D z) :=
    hD.eventually_mem (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)
  filter_upwards [hF.eventually (by simp), hinjNear] with z hz hDz
  have hslice : ContDiffAt ℝ 2 (fun q : Vec l => (z.1, q)) z.2 :=
    contDiffAt_const.prodMk contDiffAt_id
  have hcomp : ContDiffAt ℝ 2 (F ∘ fun q : Vec l => (z.1, q)) z.2 := hz.comp z.2 hslice
  refine ⟨hcomp, ?_⟩
  change Function.Injective (fderiv ℝ (fun q => F (z.1, q)) z.2)
  rw [hrestrict z (hz.differentiableAt (by simp))]
  exact hDz

end Schauder.Analyticity
