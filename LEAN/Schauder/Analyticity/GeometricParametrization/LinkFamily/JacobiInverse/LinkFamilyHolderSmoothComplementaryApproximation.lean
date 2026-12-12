import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderAngularLimit
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting

/-! # Removing the degree-one component from smooth approximants -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem holderCurvatureEvalL_smooth_value (C : AnnularChartCover A)
    (hα : α ≤ 1) (F : SmoothNormalSection A) (θ : Γ) :
    holderCurvatureEvalL C α θ (holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα F)) =
      (F.val θ).val := by
  obtain ⟨j, p, hp, rfl⟩ := C.covers θ
  let x : C.curvatureChartCore j := ⟨p, ball_subset_closedBall hp⟩
  exact (holderCurvatureEvalL_chart C _ j x).trans <|
    (holderHeightToCurvatureL_apply C hα _ j x).trans
      (smoothLinkHolderHeight_apply C hα F j (C.coreToHeight j x))

set_option maxHeartbeats 850000 in
/-- The Hölder complementary projection of a smooth normal field is the
canonical Hölder curvature tuple of a smooth normal field. -/
theorem exists_smooth_holderCurvatureComplementL (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k : ℕ) (F : SmoothNormalSection A) :
    let f := holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα F)
    ∃ G : SmoothNormalSection A, holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα G) =
      (holderCurvatureComplementL C hsphere hα k f).val := by
  intro f
  obtain ⟨φ, _, _, hφ⟩ := linkDegreeOneHolderInclusion_exists_smooth C hsphere k hα
    (holderCurvatureDegreeOneL C α k f)
  let G : SmoothNormalSection A :=
    ⟨fun θ => F.val θ - φ.val θ, fun i m => by
      simpa only [Submodule.coe_sub] using (F.property i m).sub (φ.property i m)⟩
  refine ⟨G, ?_⟩
  rw [holderCurvatureComplementL_apply, ← hφ]
  apply Subtype.ext
  funext j
  apply HolderSpace.ext
  intro x
  change (holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα G)).val j x =
    (f.val j - (holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα φ)).val j) x
  have hval (V : SmoothNormalSection A) :
      (holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα V)).val j x =
        (V.val (A.param (C.index j) (C.coreToHeight j x))).val :=
    (holderHeightToCurvatureL_apply C hα _ j x).trans
      (smoothLinkHolderHeight_apply C hα V j (C.coreToHeight j x))
  rw [HolderSpace.sub_apply, hval G,
    show f.val j x = (F.val (A.param (C.index j) (C.coreToHeight j x))).val from hval F,
    hval φ] <;> rfl

set_option maxHeartbeats 850000 in
/-- A uniformly bounded sequence of smooth Hölder approximants to a
complementary datum can be chosen smooth and complementary at each step.
The complementary projection followed by inclusion controls the new Hölder
bound through its ambient operator norm. -/
theorem exists_smooth_complementary_approx_of_tendstoUniformly (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k : ℕ)
    (f : linkNormalHolderCurvatureSpace C α) (hf : holderCurvatureDegreeOneL C α k f = 0)
    (F : ℕ → SmoothNormalSection A) (B : ℝ)
    (hBounds : ∀ n, ‖holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα (F n))‖ ≤ B * ‖f‖)
    (hLimit : TendstoUniformly (fun n θ => ((F n).val θ).val)
      (fun θ => holderCurvatureEvalL C α θ f) atTop) :
    let encode (G : SmoothNormalSection A) := holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα G)
    let P := holderCurvatureComplementL C hsphere hα k
    let Q := (holderCurvatureDegreeOneL C α k).ker.subtypeL.comp P
    ∃ G : ℕ → SmoothNormalSection A,
      (∀ n, encode (G n) = (P (encode (F n))).val) ∧
      (∀ n, holderCurvatureDegreeOneL C α k (encode (G n)) = 0) ∧
      (∀ n, ‖encode (G n)‖ ≤ (‖Q‖ * B) * ‖f‖) ∧
      TendstoUniformly (fun n θ => ((G n).val θ).val)
        (fun θ => holderCurvatureEvalL C α θ f) atTop := by
  intro encode P Q
  let π := holderCurvatureDegreeOneL C α k
  let I := (holderHeightToCurvatureL C hα).comp (linkDegreeOneHolderInclusion C hsphere k hα)
  let fn (n : ℕ) := encode (F n)
  have hRep (n : ℕ) (θ : Γ) : holderCurvatureEvalL C α θ (fn n) = ((F n).val θ).val :=
    holderCurvatureEvalL_smooth_value C hα (F n) θ
  have hUni : TendstoUniformly (fun n θ => holderCurvatureEvalL C α θ (fn n))
      (fun θ => holderCurvatureEvalL C α θ f) atTop := by
    simpa only [hRep] using hLimit
  have hAngular := tendsto_holderCurvatureJetL_of_tendstoUniformly C hUni
  have hProjection : Tendsto (fun n => π (fn n)) atTop (𝓝 0) := by
    have h := ((linkDegreeOneSubspace A k).orthogonalProjectionOnto.continuous.tendsto
      (holderCurvatureJetL C α f)).comp hAngular
    change Tendsto (fun n => π (fn n)) atTop (𝓝 (π f)) at h
    rw [show π f = 0 from hf] at h
    exact h
  have hSmall : Tendsto (fun n => ‖I (π (fn n))‖) atTop (𝓝 0) := by
    have h := (I.continuous.tendsto (0 : ↥(linkDegreeOneSubspace A k))).comp hProjection
    simpa only [Function.comp_apply, map_zero, norm_zero] using h.norm
  choose G hG using fun n => exists_smooth_holderCurvatureComplementL C hsphere hα k (F n)
  have hGval (n : ℕ) : encode (G n) = (P (fn n)).val := hG n
  refine ⟨G, hGval, ?_, ?_, ?_⟩
  · intro n
    rw [hGval n]
    exact (P (fn n)).property
  · intro n
    rw [hGval n]
    change ‖Q (fn n)‖ ≤ (‖Q‖ * B) * ‖f‖
    calc
      _ ≤ ‖Q‖ * ‖fn n‖ := Q.le_opNorm _
      _ ≤ ‖Q‖ * (B * ‖f‖) := mul_le_mul_of_nonneg_left (hBounds n) Q.opNorm_nonneg
      _ = _ := (mul_assoc _ _ _).symm
  · have hGsub (n : ℕ) : encode (G n) = fn n - I (π (fn n)) :=
      (hGval n).trans (holderCurvatureComplementL_apply C hsphere hα k (fn n))
    have hGpoint (n : ℕ) (θ : Γ) : ((G n).val θ).val = ((F n).val θ).val -
        holderCurvatureEvalL C α θ (I (π (fn n))) := by
      rw [← holderCurvatureEvalL_smooth_value C hα (G n) θ]
      change holderCurvatureEvalL C α θ (encode (G n)) = _
      rw [hGsub n, map_sub, hRep n θ]
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hLimit (ε / 2) (half_pos hε),
      hSmall.eventually_lt_const (half_pos hε)] with n hn hsmall θ
    calc
      dist (holderCurvatureEvalL C α θ f) ((G n).val θ).val ≤
          dist (holderCurvatureEvalL C α θ f) ((F n).val θ).val +
            dist ((F n).val θ).val ((G n).val θ).val := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := by
        refine add_lt_add (hn θ) ?_
        rw [hGpoint n θ, dist_eq_norm, sub_sub_cancel]
        exact (norm_holderCurvatureEvalL_apply_le C (I (π (fn n))) θ).trans_lt hsmall
      _ = ε := by ring

end

end Schauder.Analyticity
