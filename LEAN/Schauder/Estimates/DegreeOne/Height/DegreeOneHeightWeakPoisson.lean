import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightLaplacian
import Schauder.Estimates.Translation.TranslationLiftedPoisson
import Schauder.PDE.Radial.Lifting.FlatRadialLiftRegularity
import Schauder.PDE.Radial.Lifting.FlatRadialSourceIntegrability
import Schauder.PDE.Radial.Coordinates.FlatRadialSpineData
import Schauder.PDE.Radial.Coordinates.WeakPoissonAcrossRadialSpine

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem degree_one_height_weakPoisson :
∀ {k n d : ℕ} (hk : 2 ≤ k) {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (M K : ℝ≥0) (i : Fin k) (z f : Point n → Vec d),
    ContDiffOn ℝ 2 z (cylinder n 1) →
    (∀ p ∈ cylinder n 1, ‖p.1 • z p‖ ≤ (M : ℝ)) →
    (∀ p ∈ cylinder n 1, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • f p) →
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let D : Set (Vec k × Vec n) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let G (p : Vec k × Vec n) : Vec d := if p.1 = 0 then 0 else f (‖p.1‖, p.2)
    let F (x : Vec (k + n)) : Vec d :=
      ((L x).1 i / ‖(L x).1‖ ^ 2) • G (L x)
    let W (x : Vec (k + n)) : Vec d := (L x).1 i • z (‖(L x).1‖, (L x).2)
    AEStronglyMeasurable G (volume.restrict D) →
    (∀ p ∈ D, p.1 ≠ 0 → ‖G p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ)) →
    AEStronglyMeasurable W (volume.restrict B) ∧
    (∀ᵐ x ∂volume.restrict B, ‖W x‖ ≤ (M : ℝ)) ∧
    ∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B →
      (∫ x in B, (∑ j : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) • W x) =
      ∫ x in B, φ x • F x := by
  intro k n d hk α hα hα₁ M K i z f hz hbound hEq L D B G F W hG hGdecay
  let U : Set (Vec (k + n)) := B \ {x | (L x).1 = 0}
  let ℓ : Vec (k + n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp
      ((ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp L.toContinuousLinearMap)
  have hreg := flatRadialLift_contDiffOn_and_mem_cylinder (k := k) z hz
  have hℓ : ContDiffOn ℝ 2 ℓ U := ℓ.contDiff.contDiffOn
  have hW : ContDiffOn ℝ 2 W U := hℓ.smul hreg.2
  have hcoord (y : Vec k) : |y i| ≤ ‖y‖ := by
    change ‖y i‖ ≤ ‖y‖
    first
    | exact PiLp.norm_apply_le (p := 2) y i
    | exact PiLp.norm_apply_le 2 y i
    | exact PiLp.norm_apply_le y i
    | apply PiLp.norm_apply_le <;> norm_num <;> done
    | let b := EuclideanSpace.basisFun (Fin k) ℝ
      have hb : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
      simpa only [Real.norm_eq_abs, EuclideanSpace.inner_basisFun_real, hb, mul_one]
        using abs_real_inner_le_norm y (b i)
  have hWbound (x : Vec (k + n)) (hx : x ∈ U) : ‖W x‖ ≤ (M : ℝ) := by
    have hrz : ‖‖(L x).1‖ • z (‖(L x).1‖, (L x).2)‖ ≤ (M : ℝ) :=
      hbound _ (hreg.1 x hx)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hrz
    change ‖(L x).1 i • z (‖(L x).1‖, (L x).2)‖ ≤ (M : ℝ)
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hcoord (L x).1) (norm_nonneg _)).trans hrz
  have hWdata :=
    flatRadialSpine_aestronglyMeasurable_and_bound hk W (M : ℝ) hW.continuousOn hWbound

  let a (p : Vec k × Vec n) : ℝ := p.1 i / ‖p.1‖
  let G' (p : Vec k × Vec n) : Vec d := a p • G p
  have ha : Measurable a := by
    have hproj : Continuous (fun p : Vec k × Vec n => p.1 i) :=
      (EuclideanSpace.proj i).continuous.comp continuous_fst
    exact hproj.measurable.div continuous_fst.norm.measurable
  have hG'm : AEStronglyMeasurable G' (volume.restrict D) :=
    ha.aestronglyMeasurable.smul hG
  have hG'decay (p : Vec k × Vec n) (hp : p ∈ D) (hp₀ : p.1 ≠ 0) :
      ‖G' p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := by
    have ha₁ : |a p| ≤ 1 := by
      change |p.1 i / ‖p.1‖| ≤ 1
      rw [abs_div, abs_of_nonneg (norm_nonneg p.1)]
      exact (div_le_one (norm_pos_iff.mpr hp₀)).2 (hcoord p.1)
    calc
      ‖G' p‖ = |a p| * ‖G p‖ := by simp only [G', norm_smul, Real.norm_eq_abs]
      _ ≤ ‖G p‖ := mul_le_of_le_one_left (norm_nonneg _) ha₁
      _ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ) := hGdecay p hp hp₀
  have hFG : F = fun x : Vec (k + n) => ‖(L x).1‖⁻¹ • G' (L x) := by
    funext x
    let r : ℝ := ‖(L x).1‖
    let c : ℝ := (L x).1 i
    have hc : r⁻¹ * (c / r) = c / r ^ 2 := by
      by_cases hr : r = 0
      · simp [hr]
      · field_simp [hr] <;> ring
    change (c / r ^ 2) • G (L x) = r⁻¹ • ((c / r) • G (L x))
    rw [smul_smul, hc]
  have hF : IntegrableOn F B := by
    rw [hFG]
    exact integrableOn_flatRadialLift_div_radius k n d (by omega)
      α hα hα₁ K G' hG'm hG'decay

  refine ⟨hWdata.1, hWdata.2, ?_⟩
  intro φ hφ hφc hφB
  apply weakPoisson_of_bounded_offAxis_classical hk hφ hφc hφB hWdata.1
    ⟨M, hWbound⟩ hW hF
  intro x hx
  let p : Point n := (‖(L x).1‖, (L x).2)
  have hp : p ∈ cylinder n 1 := hreg.1 x (show x ∈ U from hx)
  have hx₀ : (L x).1 ≠ 0 := hx.2
  change (∑ j : Fin (k + n), fderiv ℝ (fderiv ℝ W) x
    (EuclideanSpace.single j 1) (EuclideanSpace.single j 1)) = F x
  calc
    _ = (L x).1 i • degreeOneOp k z p := sum_secondFDeriv_degreeOneHeight i z hz x hp
    _ = (L x).1 i • ((p.1 ^ 2)⁻¹ • f p) := by rw [hEq p hp]
    _ = F x := by simp only [F, G, p, if_neg hx₀, smul_smul, div_eq_mul_inv]

end Schauder
