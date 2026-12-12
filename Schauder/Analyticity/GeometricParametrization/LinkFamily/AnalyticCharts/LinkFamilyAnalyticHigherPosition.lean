import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderPosition
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSpaces
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedMeanCurvature

/-! # Analytic parametrization of the normalized embedded links -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1400000 in
/-- The actual spherical graph parametrization inherits analyticity in the
same higher Hölder norm and on the same parameter domain as its height. -/
theorem exists_analytic_higherHolder_graphChart
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) {U : Set E}
    (hU : IsOpen U) (V : E → linkNormalHolderHeightSpace C α) (n : ℕ)
    (V' : E → linkNormalChartHolderSpace C (2 + n) α) (hV' : AnalyticOnNhd ℝ V' U)
    (hLower : ∀ b ∈ U, linkHigherHolderHeightInclusionL C hα n (V' b) = V b)
    (hHeight : ∀ b ∈ U, ∀ j, ContDiffOn ℝ ∞
      (fun p => (holderHeightSection C (V b) (A.param (C.index j) p)).val) (A.param (C.index j)).source)
    (hGraph : ∀ b ∈ U, ∀ j, ContDiffOn ℝ ∞
      (fun p => (linkNormalGraphChart A (holderHeightSection C (V b)) (C.index j) p).val)
      (A.param (C.index j)).source) (j : Fin C.count) :
    ∃ P : E → CkHolderSpaceOn (2 + n) α (C.heightChartOpens j) (Vec d),
      AnalyticOnNhd ℝ P U ∧ ∀ b ∈ U, ∀ q : C.heightChartOpens j,
        P b q = (linkNormalGraphChart A (holderHeightSection C (V b)) (C.index j) q).val := by
  classical
  let Ω := C.heightChartOpens j
  let K := closedBall (C.center j) (2 * C.radius j)
  let S := (A.param (C.index j)).source
  have hc : Convex ℝ (Ω : Set (Vec l)) := convex_ball _ _
  have hΩK : (Ω : Set (Vec l)) ⊆ K := ball_subset_closedBall
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKconv : Convex ℝ K := convex_closedBall _ _
  have hS : IsOpen S := (A.param (C.index j)).open_source
  have hKS : K ⊆ S := (C.good j).2
  let f (p : Vec l) := (A.param (C.index j) p).val
  let w (b : E) (p : Vec l) := (holderHeightSection C (V b) (A.param (C.index j) p)).val
  let x (b : E) (p : Vec l) :=
    (linkNormalGraphChart A (holderHeightSection C (V b)) (C.index j) p).val
  have hf : ContDiffOn ℝ (2 + n + 1 : ℕ) f S := A.smooth_param _ _
  let X₀ := contDiffChartHolder Ω hΩK hKS hK hKconv hS hα f hf
  let P (b : E) : CkHolderSpaceOn (2 + n) α Ω (Vec d) :=
    if h : b ∈ U then contDiffChartHolder Ω hΩK hKS hK hKconv hS hα (x b)
      ((hGraph b h j).of_le (by simp)) else 0
  have hP (b : E) (hb : b ∈ U) (q : Ω) : P b q = x b q := by
    dsimp only [P]
    rw [dite_eq_left hb]
    exact contDiffChartHolder_apply Ω hΩK hKS hK hKconv hS hα _ _ q
  refine ⟨P, fun b hb => ?_, hP⟩
  let pick : linkNormalChartHolderSpace C (2 + n) α →L[ℝ]
      CkHolderSpaceOn (2 + n) α Ω (Vec d) :=
    (ContinuousLinearMap.proj j).comp (linkNormalChartHolderSpace C (2 + n) α).subtypeL
  let H := pick ∘ V'
  have hHt (a : E) (ha : a ∈ U) (q : Ω) : H a q = w a q := by
    change (V' a).val j q = (holderHeightSection C (V a) (A.param (C.index j) q)).val
    rw [← hLower a ha]
    exact (holderHeightSection_linkHigherHolderHeightInclusionL_apply C hα n (V' a) j q).symm
  have hX (q : Ω) : X₀ q = f q :=
    contDiffChartHolder_apply Ω hΩK hKS hK hKconv hS hα f hf q
  let Y₀ (q : Vec l) := f q + w b q
  have hY₀ (q : Ω) : Y₀ q = X₀ q + H b q := by rw [hX, hHt b hb]
  have hY : ContDiffOn ℝ (2 + n + 1 : ℕ) Y₀ S :=
    hf.add ((hHeight b hb j).of_le (by simp))
  have hNe (q : Vec l) (_ : q ∈ S) : Y₀ q ≠ 0 := by
    intro hz
    have hu := Metric.mem_sphere.mp
      (linkDirection_mem_sphere (holderHeightSection C (V b)) (A.param (C.index j) q) (hsphere _))
    change dist (‖Y₀ q‖⁻¹ • Y₀ q) 0 = 1 at hu
    simp [hz] at hu
  obtain ⟨G, hG, hGvalue⟩ := exists_analyticAt_normalizedChartPosition
    hc hα hΩK hKS hK hKconv hS X₀ (H b) Y₀ hY₀ hY hNe
  have hHA : AnalyticAt ℝ H b := (pick.analyticAt _).comp (hV' b hb)
  refine (hG.comp hHA).congr ?_
  filter_upwards [hHA.continuousAt.tendsto.eventually hGvalue, hU.mem_nhds hb] with a ha haU
  apply CkHolderSpaceOn.ext
  intro q
  rw [hP a haU]
  have h := ha q
  rw [hX q, hHt a haU q] at h
  exact h

end Schauder.Analyticity
