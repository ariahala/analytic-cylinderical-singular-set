import Schauder.Geometry.Link.Jacobi.LinkAmbientLaplacian
import Schauder.Geometry.Link.Jacobi.LinkAmbientGreen

/-! Green's identity for the normal Jacobi operator on a compact spherical link. -/

namespace Schauder

open Bundle MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace Manifold

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The normal Jacobi operator has zero integrated skew pairing on smooth
normal sections, using the induced link volume. -/
theorem LinkAtlas.integral_linkJacobiAt_pairing_sub_eq_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u v : SmoothNormalSection A) :
    (∫ θ : Γ,
      (let i := (A.covers θ).choose
       let p : (A.param i).source :=
         ⟨(A.param i).symm θ, (A.param i).map_target (A.covers θ).choose_spec⟩
       ⟪linkJacobiAt A u i p, (v.val θ).val⟫_ℝ -
         ⟪(u.val θ).val, linkJacobiAt A v i p⟫_ℝ) ∂A.riemannianVolume) = 0 := by
  let L (θ : Γ) : ℝ :=
    ∑ j : Fin d, A.scalarLaplacian (fun z => (u.val z).val j) θ * (v.val θ).val j
  let R (θ : Γ) : ℝ :=
    ∑ j : Fin d, (u.val θ).val j * A.scalarLaplacian (fun z => (v.val z).val j) θ
  have hrewrite :
      (∫ θ : Γ,
        (let i := (A.covers θ).choose
         let p : (A.param i).source :=
           ⟨(A.param i).symm θ, (A.param i).map_target (A.covers θ).choose_spec⟩
         ⟪linkJacobiAt A u i p, (v.val θ).val⟫_ℝ -
           ⟪(u.val θ).val, linkJacobiAt A v i p⟫_ℝ) ∂A.riemannianVolume) =
        ∫ θ, (L θ - R θ) ∂A.riemannianVolume := by
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro θ
    let i := (A.covers θ).choose
    let p : (A.param i).source :=
      ⟨(A.param i).symm θ, (A.param i).map_target (A.covers θ).choose_spec⟩
    have hθ : A.param i p = θ :=
      (A.param i).right_inv (A.covers θ).choose_spec
    have hinner (a b : Vec d) : ⟪a, b⟫_ℝ = ∑ j : Fin d, a j * b j := by
      simp only [PiLp.inner_apply, Real.inner_apply, mul_comm]
    have htrace (w : SmoothNormalSection A) (j : Fin d) :
        A.ambientHessianTrace i (fun q => (w.val (A.param i q)).val) p j =
          A.scalarLaplacian (fun z => (w.val z).val j) (A.param i p) :=
      A.ambientHessianTrace_apply w p.property j
    have hpair := A.linkJacobiAt_pairing_sub_eq_ambient hsphere u v i p
    dsimp only at hpair
    simp only [hinner, htrace] at hpair
    rw [hθ] at hpair
    change
      ⟪linkJacobiAt A u i p, (v.val θ).val⟫_ℝ -
        ⟪(u.val θ).val, linkJacobiAt A v i p⟫_ℝ = L θ - R θ
    simp only [hinner, L, R]
    exact hpair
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
  have hcoord (w : SmoothNormalSection A) (j : Fin d) :
      ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 (fun θ : Γ => (w.val θ).val j) := by
    let proj : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
    exact proj.contDiff.contMDiff.comp
      ((SmoothNormalSection.contMDiff_ambient A w).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
  have hlap (w : SmoothNormalSection A) (j : Fin d) :
      Continuous (A.scalarLaplacian (fun θ => (w.val θ).val j)) := by
    change Continuous
      (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ, Vec l)) (fun θ => (w.val θ).val j))
    exact TauCeti.Manifold.continuous_laplaceBeltrami (hcoord w j)
  have hL : Integrable L A.riemannianVolume := by
    unfold L
    refine integrable_finsetSum Finset.univ ?_
    intro j _
    exact ((hlap u j).mul (hcoord v j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR : Integrable R A.riemannianVolume := by
    unfold R
    refine integrable_finsetSum Finset.univ ?_
    intro j _
    exact ((hcoord u j).continuous.mul (hlap v j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGreen : (∫ θ, R θ ∂A.riemannianVolume) = ∫ θ, L θ ∂A.riemannianVolume :=
    A.integral_sum_mul_scalarLaplacian_eq u v
  rw [hrewrite, integral_sub hL hR, hGreen, sub_self]

end

end Schauder
