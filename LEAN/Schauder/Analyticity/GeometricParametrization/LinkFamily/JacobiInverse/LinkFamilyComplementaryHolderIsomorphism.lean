import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryHolderSurjectivity
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderAngularPairing
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderJacobiGreen

/-! # The complementary Hölder isomorphism for the projected curvature -/

namespace Schauder.Analyticity

open Metric
open scoped InnerProductSpace NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem holderCurvatureJetL_heightToCurvature_linkDegreeOneHolderInclusion_mem
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hα : α ≤ 1)
    (b : ↥(linkDegreeOneSubspace A k)) :
    holderCurvatureJetL C α
      (holderHeightToCurvatureL C hα (linkDegreeOneHolderInclusion C hsphere k hα b)) ∈
        linkDegreeOneSubspace A k := by
  obtain ⟨U, hEig, _, hU⟩ := linkDegreeOneHolderInclusion_exists_smooth C hsphere k hα b
  rw [← hU]
  let f := holderHeightToCurvatureL C hα (smoothLinkHolderHeight C hα U)
  have hrep (j : Fin C.count) (p : C.curvatureChartCore j) :
      (U.val (A.param (C.index j) p)).val = f.val j p := by
    rw [holderHeightToCurvatureL_apply, smoothLinkHolderHeight_apply]
    rfl
  change holderCurvatureJetL C α f ∈ (linkDegreeOneSubspace A k : Set (LinkJetL2 A 0))
  rw [holderCurvatureJetL_eq_smoothLinkSobolev C hsphere f U hrep,
    coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k]
  exact ⟨U, hEig, ae_smoothLinkSobolev A hsphere U⟩

private theorem eq_zero_of_holderHeightToCurvatureL_eq_zero
    (C : AnnularChartCover A) (hα : α ≤ 1) (V : linkNormalHolderHeightSpace C α)
    (hV : holderHeightToCurvatureL C hα V = 0) : V = 0 := by
  apply holderHeightSection_injective C
  funext θ
  apply Subtype.ext
  rw [← holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection C hα V θ,
    ← holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection C hα 0 θ, hV]
  simp only [map_zero]

private theorem bijective_and_norm_le_of_bounded_complementary_preimages
    {E F P Q : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup P]
    [NormedAddCommGroup Q] [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ P] [NormedSpace ℝ Q]
    (p : E →L[ℝ] P) (q : F →L[ℝ] Q) (D : p.ker →L[ℝ] q.ker)
    (B : ℝ) (hB : 0 < B) (hKernel : ∀ V, (D V).val = 0 → V.val = 0)
    (hRight : ∀ f, ∃ V, D V = f ∧ ‖V.val‖ ≤ B * ‖f.val‖) :
    Function.Bijective D ∧ ∃ b : ℝ, 0 < b ∧ ∀ V, ‖V.val‖ ≤ b * ‖(D V).val‖ := by
  have hInj : Function.Injective D := (injective_iff_map_eq_zero D).mpr fun V hV =>
    Subtype.ext (hKernel V (congrArg Subtype.val hV))
  have hSurj : Function.Surjective D := fun f => by
    obtain ⟨V, hV, _⟩ := hRight f
    exact ⟨V, hV⟩
  refine ⟨⟨hInj, hSurj⟩, B, hB, fun V => ?_⟩
  obtain ⟨W, hW, hBound⟩ := hRight (D V)
  exact (hInj hW) ▸ hBound

set_option maxHeartbeats 3200000 in
/-- The complementary derivative of the geometric projected curvature is
bijective. Its inverse satisfies the complementary Hölder Schauder estimate. -/
theorem AnnularChartCover.bijective_and_norm_le_holderComplementaryCurvatureDerivative
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hk : k = l + 1)
    (hα : 0 < α) (hα₁ : α < 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M) :
    let D := holderComplementaryCurvatureDerivative C hsphere hα₁.le k M
    Function.Bijective D ∧ ∃ B : ℝ, 0 < B ∧ ∀ V, ‖V.val‖ ≤ B * ‖(D V).val‖ := by
  intro D
  let T := holderHeightToCurvatureL C hα₁.le
  let J := holderCurvatureJetL C α
  let π := holderCurvatureDegreeOneL C α k
  let P := holderHeightDegreeOneL C hα₁.le k
  let I := linkDegreeOneHolderInclusion C hsphere k hα₁.le
  let L := fderiv ℝ M 0
  obtain ⟨B, hB, hSolve⟩ := C.exists_holderHeight_complement_of_projectedJacobi hsphere k hk hα hα₁
  have hRight (f : π.ker) :
      ∃ V : P.ker, L V.val = f.val ∧ D V = f ∧ ‖V.val‖ ≤ B * ‖f.val‖ := by
    obtain ⟨V, hV, hNorm, hEq⟩ := hSolve f.val f.property
    let W : P.ker := ⟨V, hV⟩
    have hStrong : L V = f.val :=
      fderiv_projectedMeanCurvature_eq_of_projectedJacobi_chart C hsphere M hε hM hGeo V f.val hEq
    refine ⟨W, hStrong, ?_, hNorm⟩
    change holderCurvatureComplementL C hsphere hα₁.le k (L V) = f
    rw [hStrong]
    exact holderCurvatureComplementL_apply_ker C hsphere hα₁.le k f
  have hKernel (V : P.ker) (hV : (D V).val = 0) : V.val = 0 := by
    let f : π.ker := ⟨T V.val, V.property⟩
    obtain ⟨W, hW, _, _⟩ := hRight f
    have hLift : L V.val = T (I (π (L V.val))) := by
      change (holderCurvatureComplementL C hsphere hα₁.le k (L V.val)).val = 0 at hV
      rw [holderCurvatureComplementL_apply] at hV
      exact sub_eq_zero.mp hV
    have hLeft : J (L V.val) ∈ linkDegreeOneSubspace A k := hLift.symm ▸
      holderCurvatureJetL_heightToCurvature_linkDegreeOneHolderInclusion_mem
        C hsphere k hα₁.le (π (L V.val))
    have hRightOrth : J (T W.val) ∈ (linkDegreeOneSubspace A k)ᗮ := by
      apply (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := linkDegreeOneSubspace A k)).mp
      exact W.property
    have hGreen : ⟪J (L V.val), J (T W.val)⟫_ℝ = ⟪J (T V.val), J (L W.val)⟫_ℝ := by
      rw [inner_holderCurvatureJetL_eq_integral C (L V.val) (T W.val),
        inner_holderCurvatureJetL_eq_integral C (T V.val) (L W.val)]
      simpa only [T, L, holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection] using
        integral_inner_fderiv_projectedLinkCurvature_eq C hsphere M hε hM hGeo V.val W.val
    have hInner : ⟪J (T V.val), J (T V.val)⟫_ℝ = 0 := by
      calc
        _ = ⟪J (T V.val), J (L W.val)⟫_ℝ :=
          congrArg (fun F : linkNormalHolderCurvatureSpace C α => ⟪J (T V.val), J F⟫_ℝ) hW.symm
        _ = ⟪J (L V.val), J (T W.val)⟫_ℝ := hGreen.symm
        _ = 0 := Submodule.inner_right_of_mem_orthogonal hLeft hRightOrth
    have hJet : J (T V.val) = 0 := inner_self_eq_zero.mp hInner
    have hf : T V.val = 0 := (injective_iff_map_eq_zero J).mp (holderCurvatureJetL_injective C) _ hJet
    exact eq_zero_of_holderHeightToCurvatureL_eq_zero C hα₁.le V.val hf
  have hBounded (f : π.ker) : ∃ V : P.ker, D V = f ∧ ‖V.val‖ ≤ B * ‖f.val‖ := by
    obtain ⟨V, _, hV, hNorm⟩ := hRight f
    exact ⟨V, hV, hNorm⟩
  let X := linkNormalHolderHeightSpace C α
  let Y := linkNormalHolderCurvatureSpace C α
  let E := linkDegreeOneSubspace A k
  exact @bijective_and_norm_le_of_bounded_complementary_preimages ↥X ↥Y ↥E ↥E
    (Submodule.normedAddCommGroup X) (Submodule.normedAddCommGroup Y)
    (Submodule.normedAddCommGroup E) (Submodule.normedAddCommGroup E)
    (Submodule.normedSpace X) (Submodule.normedSpace Y)
    (Submodule.normedSpace E) (Submodule.normedSpace E)
    P π D B hB hKernel hBounded

end Schauder.Analyticity
