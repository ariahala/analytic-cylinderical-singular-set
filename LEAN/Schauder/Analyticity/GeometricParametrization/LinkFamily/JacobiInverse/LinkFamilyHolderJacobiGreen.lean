import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting
import Schauder.Geometry.Link.Jacobi.LinkAmbientLaplacian
import Schauder.Geometry.Link.Jacobi.LinkScalarGreen

/-! # Green's identity for the Hölder Jacobi derivative -/

namespace Schauder.Analyticity

open Bundle Filter MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff InnerProductSpace Manifold NNReal Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The ambient value of a compatible Hölder height is intrinsically `C²`. -/
theorem contMDiff_holderHeightSection (C : AnnularChartCover A)
    (V : linkNormalHolderHeightSpace C α) :
    let _ := A.chartedSpace
    ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 2 (fun θ : Γ => (holderHeightSection C V θ).val) := by
  let _ := A.chartedSpace
  change ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 2 (fun θ : Γ => (holderHeightSection C V θ).val)
  intro θ
  obtain ⟨j, p, hp, rfl⟩ := C.covers θ
  let x := A.param (C.index j)
  let U (q : Vec l) := (holderHeightSection C V (x q)).val
  have hpΩ : p ∈ C.heightChartOpens j :=
    ball_subset_ball (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) hp
  have hpx : p ∈ x.source := (C.good j).2 (ball_subset_closedBall hpΩ)
  have hU : ContDiffAt ℝ 2 U p :=
    ((V.val j).contDiffOn (holderHeightSection_apply C V j)).contDiffAt
      ((C.heightChartOpens j).isOpen.mem_nhds hpΩ)
  have hθ : x p ∈ x.target := x.map_source hpx
  have hx : ContMDiffAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) 2 x.symm (x p) :=
    (A.contMDiffAt_param_symm hθ).of_le (by simp)
  have hU' : ContMDiffAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 2 U (x.symm (x p)) := by
    rw [x.left_inv hpx]
    exact hU.contMDiffAt
  apply (hU'.comp (x p) hx).congr_of_eventuallyEq
  filter_upwards [x.open_target.mem_nhds hθ] with z hz
  change (holderHeightSection C V z).val = (holderHeightSection C V (x (x.symm z))).val
  rw [x.right_inv hz]

private theorem ambientHessianTrace_apply_of_contMDiff (A : LinkAtlas l Γ) (u : Γ → Vec d)
    (hu : letI := A.chartedSpace; ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 2 u)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (j : Fin d) :
    A.ambientHessianTrace i (u ∘ A.param i) p j =
      A.scalarLaplacian (fun θ => u θ j) (A.param i p) := by
  let _ := A.chartedSpace
  let x := A.param i
  let f := u ∘ x
  let coord : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
  let v := coord ∘ u
  have hv : ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 v := coord.contDiff.contMDiff.comp hu
  have hf {q : Vec l} (hq : q ∈ x.source) : ContDiffAt ℝ 2 f q :=
    contMDiffAt_iff_contDiffAt.mp
      ((hu (x q)).comp q ((A.contMDiffAt_param hq).of_le (by simp)))
  have hD (a : Fin l) {q : Vec l} (hq : q ∈ x.source) :
      chartPartial a (v ∘ x) q = coord (chartPartial a f q) := by
    change chartPartial a (coord ∘ f) q = _
    simp only [chartPartial, coord.fderiv_comp_left ((hf hq).differentiableAt (by norm_num)),
      ContinuousLinearMap.comp_apply]
  have hD₂ (a b : Fin l) : chartPartial a (chartPartial b (v ∘ x)) p =
      coord (chartPartial a (chartPartial b f) p) := by
    have hEq : chartPartial b (v ∘ x) =ᶠ[𝓝 p] coord ∘ chartPartial b f := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq using hD b hq
    have hd : DifferentiableAt ℝ (chartPartial b f) p :=
      (((hf hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    simp only [chartPartial, hEq.fderiv_eq, coord.fderiv_comp_left hd, ContinuousLinearMap.comp_apply]
  change coord (A.ambientHessianTrace i f p) = A.scalarLaplacian v (x p)
  rw [A.scalarLaplacian_param hv hp]
  have hD₁ (a : Fin l) : chartPartial a (v ∘ A.param i) p =
      coord (chartPartial a f p) := hD a hp
  have hD₂' (a b : Fin l) : chartPartial a (chartPartial b (v ∘ A.param i)) p =
      coord (chartPartial a (chartPartial b f) p) := hD₂ a b
  simp only [LinkAtlas.ambientHessianTrace, map_sum, map_smul, smul_eq_mul, map_sub, hD₂', hD₁]

private theorem projectedJacobi_skew_eq_scalarLaplacian (A : LinkAtlas l Γ)
    (u w : NormalSection Γ)
    (hu : letI := A.chartedSpace
      ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 2 (fun θ => (u θ).val))
    (hw : letI := A.chartedSpace
      ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 2 (fun θ => (w θ).val))
    (i : Fin A.count) (p : (A.param i).source) :
    let θ := A.param i p.val
    ⟪projectedNormalGraphCurvatureLinearizationOfJet A u i p, (w θ).val⟫_ℝ -
      ⟪(u θ).val, projectedNormalGraphCurvatureLinearizationOfJet A w i p⟫_ℝ =
      (∑ j : Fin d, A.scalarLaplacian (fun ζ => (u ζ).val j) θ * (w θ).val j) -
        (∑ j : Fin d, (u θ).val j * A.scalarLaplacian (fun ζ => (w ζ).val j) θ) := by
  intro θ
  let N := sphericalNormalFiber Γ θ
  let U := (u θ).val
  let W := (w θ).val
  let F (v : NormalSection Γ) := A.ambientHessianTrace i (fun q => (v (A.param i q)).val) p.val
  let B := linkSecondFormFrame A i p
  let potential (v : Vec d) := ∑ a : Fin d, ∑ b : Fin d, ⟪B a b, v⟫_ℝ • B a b
  have hPot : ⟪potential U, W⟫_ℝ = ⟪U, potential W⟫_ℝ := by
    simp only [potential, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [real_inner_comm (B a b) U, mul_comm]
  have hPU : N.starProjection U = U := Submodule.starProjection_eq_self_iff.mpr (u θ).property
  have hPW : N.starProjection W = W := Submodule.starProjection_eq_self_iff.mpr (w θ).property
  have hLeft : ⟪N.starProjection (F u), W⟫_ℝ = ⟪F u, W⟫_ℝ := by
    rw [N.inner_starProjection_left_eq_right, hPW]
  have hRight : ⟪U, N.starProjection (F w)⟫_ℝ = ⟪U, F w⟫_ℝ := by
    rw [← N.inner_starProjection_left_eq_right, hPU]
  have hInner (a b : Vec d) : ⟪a, b⟫_ℝ = ∑ j : Fin d, a j * b j := by
    simp only [PiLp.inner_apply, Real.inner_apply]
  have hTr (v : NormalSection Γ)
      (hv : letI := A.chartedSpace
        ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) 2 (fun η => (v η).val)) (j : Fin d) :
      F v j = A.scalarLaplacian (fun ζ => (v ζ).val j) θ :=
    ambientHessianTrace_apply_of_contMDiff A _ hv p.property j
  change ⟪N.starProjection (F u) + (2 : ℝ) • potential U + (l : ℝ) • U, W⟫_ℝ -
    ⟪U, N.starProjection (F w) + (2 : ℝ) • potential W + (l : ℝ) • W⟫_ℝ = _
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    hLeft, hRight, hPot]
  have hA := hInner (F u) W
  have hB := hInner U (F w)
  simp only [hTr u hu, W] at hA
  simp only [hTr w hw, U] at hB
  rw [← hA, ← hB]
  ring

set_option maxHeartbeats 850000 in
/-- The Hölder curvature derivative is symmetric under the angular `L²` pairing. -/
theorem integral_inner_fderiv_projectedLinkCurvature_eq
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (V W : linkNormalHolderHeightSpace C α) :
    (∫ θ : Γ, ⟪holderCurvatureEvalL C α θ (fderiv ℝ M 0 V),
      (holderHeightSection C W θ).val⟫_ℝ ∂A.riemannianVolume) =
    ∫ θ : Γ, ⟪(holderHeightSection C V θ).val,
      holderCurvatureEvalL C α θ (fderiv ℝ M 0 W)⟫_ℝ ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let _ : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  let v (θ : Γ) := (holderHeightSection C V θ).val
  let w (θ : Γ) := (holderHeightSection C W θ).val
  let L (θ : Γ) := ∑ j : Fin d, A.scalarLaplacian (fun ζ => v ζ j) θ * w θ j
  let R (θ : Γ) := ∑ j : Fin d, v θ j * A.scalarLaplacian (fun ζ => w ζ j) θ
  have hcoord (Z : linkNormalHolderHeightSpace C α) (j : Fin d) :
      ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 (fun θ : Γ => (holderHeightSection C Z θ).val j) := by
    let proj : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
    exact proj.contDiff.contMDiff.comp (contMDiff_holderHeightSection C Z)
  have hlap (Z : linkNormalHolderHeightSpace C α) (j : Fin d) :
      Continuous (A.scalarLaplacian (fun θ => (holderHeightSection C Z θ).val j)) := by
    change Continuous (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ, Vec l))
      (fun θ => (holderHeightSection C Z θ).val j))
    exact TauCeti.Manifold.continuous_laplaceBeltrami (hcoord Z j)
  have hLint (j : Fin d) : Integrable
      (fun θ => A.scalarLaplacian (fun ζ => v ζ j) θ * w θ j) A.riemannianVolume :=
    ((hlap V j).mul (hcoord W j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hRint (j : Fin d) : Integrable
      (fun θ => v θ j * A.scalarLaplacian (fun ζ => w ζ j) θ) A.riemannianVolume :=
    ((hcoord V j).continuous.mul (hlap W j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hGreen : (∫ θ, R θ ∂A.riemannianVolume) = ∫ θ, L θ ∂A.riemannianVolume := by
    simp only [L, R, integral_finsetSum Finset.univ (fun j _ => hLint j),
      integral_finsetSum Finset.univ (fun j _ => hRint j)]
    exact Finset.sum_congr rfl fun j _ => A.integral_mul_scalarLaplacian_eq (hcoord V j) (hcoord W j)
  have hpairLeft : Integrable (fun θ : Γ => ⟪holderCurvatureEvalL C α θ (fderiv ℝ M 0 V), w θ⟫_ℝ)
      A.riemannianVolume :=
    ((continuous_holderCurvatureEvalL C (fderiv ℝ M 0 V)).inner
      (contMDiff_holderHeightSection C W).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpairRight : Integrable (fun θ : Γ => ⟪v θ, holderCurvatureEvalL C α θ (fderiv ℝ M 0 W)⟫_ℝ)
      A.riemannianVolume :=
    ((contMDiff_holderHeightSection C V).continuous.inner
      (continuous_holderCurvatureEvalL C (fderiv ℝ M 0 W))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply sub_eq_zero.mp
  rw [← integral_sub hpairLeft hpairRight]
  calc
    _ = ∫ θ, (L θ - R θ) ∂A.riemannianVolume := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro θ
      obtain ⟨j, p, hp, rfl⟩ := C.covers θ
      let q : C.curvatureChartCore j := ⟨p, ball_subset_closedBall hp⟩
      let hp₀ : p ∈ (A.param (C.index j)).source := (C.good j).2
        (closedBall_subset_closedBall (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) q.property)
      let p₀ : (A.param (C.index j)).source := ⟨p, hp₀⟩
      have hChart (Z : linkNormalHolderHeightSpace C α) :
          holderCurvatureEvalL C α (A.param (C.index j) p) (fderiv ℝ M 0 Z) =
            projectedNormalGraphCurvatureLinearizationOfJet A (holderHeightSection C Z) (C.index j) p₀ :=
        (holderCurvatureEvalL_chart C (fderiv ℝ M 0 Z) j q).trans
          (fderiv_projectedMeanCurvature_on_normalHolderSections_apply A C hsphere M hε hM hGeo
            Z _ (holderHeightSection_apply C Z) j q)
      dsimp only
      rw [hChart V, hChart W]
      exact projectedJacobi_skew_eq_scalarLaplacian A _ _ (contMDiff_holderHeightSection C V)
        (contMDiff_holderHeightSection C W) (C.index j) p₀
    _ = 0 := by
      rw [integral_sub (integrable_finsetSum Finset.univ (fun j _ => hLint j))
        (integrable_finsetSum Finset.univ (fun j _ => hRint j)), hGreen, sub_self]

end

end Schauder.Analyticity
