import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartInversion
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartLinear
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartSmooth
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderChartProduct
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderNormalProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyInverseMetric
import TauCeti.Analysis.Matrix.Normed

/-! # Gram matrices and their inverse on higher Hölder charts -/

namespace Schauder.Analyticity

open Filter Set TauCeti TopologicalSpace ContinuousLinearMap
open scoped NNReal ContDiff Topology InnerProductSpace Matrix.Norms.Operator

open private inverseGram_rankOne_eq_starProjection_orthogonal from
  Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderNormalProjection

noncomputable section

attribute [local instance] Matrix.linftyOpTopologicalSpace

set_option maxHeartbeats 850000

variable {l d n k : ℕ} {α : ℝ≥0} {Ω : Opens (Vec l)}

private abbrev ChartField (k : ℕ) (α : ℝ≥0) (Ω : Opens (Vec l)) (F : Type*)
    [NormedAddCommGroup F] [NormedSpace ℝ F] := CkHolderSpaceOn k α Ω F

private def matrixEntryL (a b : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj b).comp
    ((ContinuousLinearMap.proj a).comp (Matrix.ofContinuousLinearEquiv ℝ).symm.toContinuousLinearMap)

@[simp]
private theorem matrixEntryL_apply (a b : Fin n) (W : Matrix (Fin n) (Fin n) ℝ) :
    matrixEntryL a b W = W a b := rfl

private def singleEntryL (a b : Fin n) : ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Matrix.single a b 1)

private theorem singleEntryL_apply (a b i j : Fin n) (x : ℝ) :
    singleEntryL a b x i j = if a = i ∧ b = j then x else 0 := by
  by_cases h : a = i ∧ b = j <;> simp [singleEntryL, h]

/-- The Gram matrix of a Hölder frame, as one matrix-valued chart field. -/
def higherHolderChartGram (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (W : Fin n → ChartField k α Ω (Vec d)) : ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ) :=
  ∑ a, ∑ b, chartHolderCompLeftL (singleEntryL a b)
    (holderChartBilinearL (innerSL ℝ (E := Vec d)) hconv hα (W a) (W b))

@[simp]
theorem higherHolderChartGram_apply (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (W : Fin n → ChartField k α Ω (Vec d)) (q : Ω) :
    higherHolderChartGram hconv hα W q = Matrix.gram ℝ (fun a => W a q) := by
  ext i j
  change (chartHolderEvalL q (higherHolderChartGram hconv hα W)) i j = _
  simp only [higherHolderChartGram, map_sum, Matrix.sum_apply, chartHolderEvalL_apply,
    chartHolderCompLeftL_apply, holderChartBilinearL_apply, singleEntryL_apply,
    Matrix.gram_apply]
  simp [ite_and]
  rfl

/-- The Gram field is analytic in the chart Hölder frame. -/
theorem analyticAt_higherHolderChartGram (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (W : Fin n → ChartField k α Ω (Vec d)) : AnalyticAt ℝ (higherHolderChartGram hconv hα) W := by
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  let U := holderChartBilinearL (k := k) (innerSL ℝ (E := Vec d)) hconv hα
  let E (i : Fin n) : (Fin n → ChartField k α Ω (Vec d)) →L[ℝ] ChartField k α Ω (Vec d) :=
    ContinuousLinearMap.proj i
  exact ((chartHolderCompLeftL (singleEntryL a b)).analyticAt _).comp
    ((U.analyticAt_bilinear (W a, W b)).comp₂ ((E a).analyticAt W) ((E b).analyticAt W))

/-- Near a regular chart matrix with a represented inverse, pointwise
matrix inversion has a higher Hölder analytic realization. -/
theorem exists_analyticAt_higherHolderMatrixInverse
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (one : ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ))
    (hone : ∀ q : Ω, one q = 1)
    (G₀ J₀ : ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ))
    (hG₀ : ∀ q : Ω, (G₀ q).det ≠ 0) (hJ₀ : ∀ q : Ω, J₀ q = (G₀ q)⁻¹) :
    ∃ I : ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ) →
        ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ),
      I G₀ = J₀ ∧ AnalyticAt ℝ I G₀ ∧
        ∀ᶠ G in 𝓝 G₀, ∀ q : Ω, I G q = (G q)⁻¹ ∧ (G q).det ≠ 0 := by
  let M := holderChartBilinearL (k := k)
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)) hconv hα
  obtain ⟨I, hI, hA, hOne⟩ := exists_analyticAt_pointwise_mul_eq_one M one chartHolderEvalL
    (fun u v h => CkHolderSpaceOn.ext h) (fun q u v => by simp [M]) hone G₀ J₀
    (fun q => by
      change G₀ q * J₀ q = 1
      rw [hJ₀]
      exact Matrix.mul_nonsing_inv _ (hG₀ q).isUnit)
    (fun q => by
      change J₀ q * G₀ q = 1
      rw [hJ₀]
      exact Matrix.nonsing_inv_mul _ (hG₀ q).isUnit)
  refine ⟨I, hI, hA, hOne.mono fun G hG q => ⟨(Matrix.inv_eq_right_inv (hG q)).symm, ?_⟩⟩
  intro hdet
  have h := congrArg Matrix.det (hG q)
  simp only [chartHolderEvalL_apply, Matrix.det_mul, hdet, zero_mul, Matrix.det_one] at h
  exact zero_ne_one h

/-- The inverse Gram field of a fixed smooth regular frame belongs to the
higher Hölder space on a convex chart with compact closure. -/
theorem exists_higherHolderChartGramInverse_of_contDiffOn
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) {K U : Set (Vec l)}
    (hΩK : (Ω : Set (Vec l)) ⊆ K) (hKU : K ⊆ U) (hK : IsCompact K)
    (hKconv : Convex ℝ K) (hU : IsOpen U)
    (W : Fin n → ChartField k α Ω (Vec d)) (f : Vec l → Fin n → Vec d)
    (hW : ∀ a (q : Ω), f q a = W a q)
    (hf : ∀ a, ContDiffOn ℝ (k + 1 : ℕ) (fun q => f q a) U)
    (hreg : ∀ q ∈ U, (Matrix.gram ℝ (f q)).det ≠ 0) :
    ∃ I : ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ),
      ∀ q : Ω, I q = (higherHolderChartGram hconv hα W q)⁻¹ := by
  let inverse (q : Vec l) := (Matrix.gram ℝ (f q))⁻¹
  let e : (Fin n → Fin n → ℝ) ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ := Matrix.ofContinuousLinearEquiv ℝ
  have hInv : ContDiffOn ℝ (k + 1 : ℕ) inverse U := by
    intro q hq
    have hf' : ContDiffAt ℝ (k + 1 : ℕ) f q :=
      contDiffAt_pi.mpr fun a => (hf a).contDiffAt (hU.mem_nhds hq)
    have hEntries : ContDiffAt ℝ (k + 1 : ℕ) (fun q a b => inverse q a b) q := by
      refine contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => ?_
      exact ((analyticAt_inverseGram_apply (hreg q hq) a b).contDiffAt).comp q hf'
    exact (e.contDiff.contDiffAt.comp q hEntries).contDiffWithinAt
  refine ⟨contDiffChartHolder Ω hΩK hKU hK hKconv hU hα inverse hInv, ?_⟩
  intro q
  rw [contDiffChartHolder_apply, higherHolderChartGram_apply]
  change (Matrix.gram ℝ (f q))⁻¹ = _
  congr 2
  funext a
  exact hW a q

/-- The orthogonal normal part of a vector field obtained by removing the
component in the span of a higher Hölder frame. -/
def higherHolderChartNormalPart
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (W : Fin n → ChartField k α Ω (Vec d))
    (J : ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ)) (Z : ChartField k α Ω (Vec d)) :
    ChartField k α Ω (Vec d) :=
  let inner := holderChartBilinearL (k := k) (innerSL ℝ (E := Vec d)) hconv hα
  let mul := holderChartBilinearL (k := k) (ContinuousLinearMap.mul ℝ ℝ) hconv hα
  let smul := holderChartBilinearL (k := k) (lsmul ℝ ℝ (E := Vec d)) hconv hα
  let entry (a b : Fin n) : ChartField k α Ω ℝ := chartHolderCompLeftL (matrixEntryL a b) J
  Z - ∑ a : Fin n, ∑ b : Fin n, smul (mul (entry a b) (inner (W b) Z)) (W a)

/-- The higher Hölder normal part evaluates to the pointwise geometric
orthogonal projection whenever the Gram matrix is regular. -/
theorem higherHolderChartNormalPart_apply
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (W : Fin n → ChartField k α Ω (Vec d))
    (J : ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ)) (Z : ChartField k α Ω (Vec d)) (q : Ω)
    (hJ : J q = (Matrix.gram ℝ (fun a => W a q))⁻¹)
    (hReg : (Matrix.gram ℝ (fun a => W a q)).det ≠ 0) :
    higherHolderChartNormalPart hconv hα W J Z q =
      (Submodule.span ℝ (Set.range (fun a => W a q)))ᗮ.starProjection (Z q) := by
  have h := congrArg (fun L : Vec d →L[ℝ] Vec d => L (Z q))
    (inverseGram_rankOne_eq_starProjection_orthogonal (fun a => W a q) hReg)
  change chartHolderEvalL q (higherHolderChartNormalPart hconv hα W J Z) = _
  simp only [higherHolderChartNormalPart, map_sub, map_sum, chartHolderEvalL_apply,
    holderChartBilinearL_apply, chartHolderCompLeftL_apply, matrixEntryL_apply,
    ContinuousLinearMap.lsmul_apply, hJ]
  simp only [sub_apply, ContinuousLinearMap.id_apply, sum_apply, smul_apply,
    InnerProductSpace.rankOne_apply, smul_smul] at h
  exact h

/-- The normal part is analytic in the field, frame, and inverse Gram field. -/
theorem analyticAt_higherHolderChartNormalPart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E}
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (W : E → Fin n → ChartField k α Ω (Vec d))
    (J : E → ChartField k α Ω (Matrix (Fin n) (Fin n) ℝ)) (Z : E → ChartField k α Ω (Vec d))
    (hW : ∀ a, AnalyticAt ℝ (fun u => W u a) z) (hJ : AnalyticAt ℝ J z) (hZ : AnalyticAt ℝ Z z) :
    AnalyticAt ℝ (fun u => higherHolderChartNormalPart hconv hα (W u) (J u) (Z u)) z := by
  apply hZ.sub
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  let inner := holderChartBilinearL (k := k) (innerSL ℝ (E := Vec d)) hconv hα
  let mul := holderChartBilinearL (k := k) (ContinuousLinearMap.mul ℝ ℝ) hconv hα
  let smul := holderChartBilinearL (k := k) (lsmul ℝ ℝ (E := Vec d)) hconv hα
  let entry := chartHolderCompLeftL (k := k) (α := α) (Ω := Ω) (matrixEntryL a b)
  have he : AnalyticAt ℝ (fun u => entry (J u)) z := (entry.analyticAt _).comp hJ
  have hI : AnalyticAt ℝ (fun u => inner (W u b) (Z u)) z :=
    (inner.analyticAt_bilinear (W z b, Z z)).comp₂ (hW b) hZ
  have hC := (mul.analyticAt_bilinear (entry (J z), inner (W z b) (Z z))).comp₂ he hI
  exact (smul.analyticAt_bilinear (mul (entry (J z)) (inner (W z b) (Z z)), W z a)).comp₂ hC (hW a)

end

end Schauder.Analyticity
