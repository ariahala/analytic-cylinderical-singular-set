import Schauder.Geometry.Link.Jacobi.LinkScalarGreen
import Schauder.Geometry.Link.Charts.LinkTangentFiber

/-! Green's identity for the coordinatewise scalar Laplacian of a smooth
normal section. -/

namespace Schauder

open Bundle MeasureTheory
open scoped BigOperators ContDiff Manifold

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The ambient-coordinate scalar Laplacians satisfy Green's identity with
respect to the induced link volume. -/
theorem LinkAtlas.integral_sum_mul_scalarLaplacian_eq (A : LinkAtlas l Γ)
    (u v : SmoothNormalSection A) :
    (∫ θ, ∑ a : Fin d, (u.val θ).val a *
      A.scalarLaplacian (fun z => (v.val z).val a) θ ∂A.riemannianVolume) =
    ∫ θ, ∑ a : Fin d, A.scalarLaplacian (fun z => (u.val z).val a) θ *
      (v.val θ).val a ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  letI : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  have hcoord (w : SmoothNormalSection A) (a : Fin d) :
      ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 (fun θ : Γ => (w.val θ).val a) := by
    let proj : Vec d →L[ℝ] ℝ := EuclideanSpace.proj a
    exact proj.contDiff.contMDiff.comp
      ((SmoothNormalSection.contMDiff_ambient A w).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
  have hlap (w : SmoothNormalSection A) (a : Fin d) :
      Continuous (A.scalarLaplacian (fun θ => (w.val θ).val a)) := by
    change Continuous
      (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ, Vec l)) (fun θ => (w.val θ).val a))
    exact TauCeti.Manifold.continuous_laplaceBeltrami (hcoord w a)
  have hleft (a : Fin d) :
      Integrable (fun θ => (u.val θ).val a *
        A.scalarLaplacian (fun z => (v.val z).val a) θ) A.riemannianVolume :=
    ((hcoord u a).continuous.mul (hlap v a)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hright (a : Fin d) :
      Integrable (fun θ => A.scalarLaplacian (fun z => (u.val z).val a) θ *
        (v.val θ).val a) A.riemannianVolume :=
    ((hlap u a).mul (hcoord v a).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    (∫ θ, ∑ a : Fin d, (u.val θ).val a *
        A.scalarLaplacian (fun z => (v.val z).val a) θ ∂A.riemannianVolume) =
      ∑ a : Fin d, ∫ θ, (u.val θ).val a *
        A.scalarLaplacian (fun z => (v.val z).val a) θ ∂A.riemannianVolume := by
          rw [integral_finsetSum Finset.univ (fun a _ => hleft a)]
    _ = ∑ a : Fin d, ∫ θ, A.scalarLaplacian (fun z => (u.val z).val a) θ *
        (v.val θ).val a ∂A.riemannianVolume := by
          apply Finset.sum_congr rfl
          intro a ha
          exact A.integral_mul_scalarLaplacian_eq (hcoord u a) (hcoord v a)
    _ = ∫ θ, ∑ a : Fin d, A.scalarLaplacian (fun z => (u.val z).val a) θ *
        (v.val θ).val a ∂A.riemannianVolume := by
          rw [integral_finsetSum Finset.univ (fun a _ => hright a)]

end

end Schauder
