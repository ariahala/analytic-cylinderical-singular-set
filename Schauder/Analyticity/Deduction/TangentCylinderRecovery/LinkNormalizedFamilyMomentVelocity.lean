import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneLift
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyUniformHeightLimit
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkParameterUniqueness

/-! # Jacobi velocities of the normalized family at the model link -/

namespace Schauder.Analyticity

open scoped NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem hasDerivAt_eval_comp_smul_zero {X Y Z : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {V : X → Y} {D : X →L[ℝ] Y}
    (hV : HasFDerivAt V D 0) (b : X) (P : Y →L[ℝ] Z) :
    HasDerivAt (fun t : ℝ => P (V (t • b))) (P (D b)) 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const b
  have hpath := hV.comp_hasDerivAt_of_eq (0 : ℝ) hline (zero_smul ℝ b).symm
  exact P.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hpath

set_option maxHeartbeats 1000000 in
/-- Along each label direction, the spherical graph has the smooth Jacobi
velocity representing that label. A nonzero label moves some link point. -/
theorem exists_smooth_modelLinkVelocity (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (hα : α ≤ 1) (V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C α)
    (hzero : holderHeightSection C (V 0) = 0)
    (hV : HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα) 0)
    (b : ↥(linkDegreeOneSubspace A k)) :
    ∃ v : SmoothNormalSection A, satisfies_link_eigen_equation A ((k : ℝ) - 1) v ∧
      normalizedLinkParameter A k v b ∧
      (∀ θ, HasDerivAt (fun t : ℝ => linkDirection (holderHeightSection C (V (t • b))) θ)
        (v.val θ).val 0) ∧ (b ≠ 0 → ∃ θ, (v.val θ).val ≠ 0) := by
  obtain ⟨v, heig, hparam, hv⟩ := linkDegreeOneHolderInclusion_exists_smooth C hsphere k hα b
  refine ⟨v, heig, hparam, ?_, ?_⟩
  · intro θ
    let N := sphericalNormalFiber Γ θ
    let F := (holderCurvatureEvalL C α θ).comp (holderHeightToCurvatureL C hα)
    have hF (W : linkNormalHolderHeightSpace C α) : F W = (holderHeightSection C W θ).val :=
      holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection C hα W θ
    let E := F.codRestrict N (fun W => (hF W) ▸ (holderHeightSection C W θ).property)
    have hE (W : linkNormalHolderHeightSpace C α) : E W = holderHeightSection C W θ :=
      Subtype.ext (hF W)
    have hheight := hasDerivAt_eval_comp_smul_zero (X := ↥(linkDegreeOneSubspace A k))
      (Y := ↥(linkNormalHolderHeightSpace C α)) (Z := ↥N) (V := V)
      (D := linkDegreeOneHolderInclusion C hsphere k hα) hV b E
    have hθ : HasDerivAt (fun t : ℝ => holderHeightSection C (V (t • b)) θ) (v.val θ) 0 := by
      simpa only [Function.comp_def, hE, ← hv, holderHeightSection_smoothLinkHolderHeight] using hheight
    exact (hasFDerivAt_linkDirection_normalHeight θ (hsphere θ)).comp_hasDerivAt_of_eq 0 hθ
      (by rw [zero_smul, hzero]; rfl)
  · intro hb
    by_contra! h
    have hzeroV : v.val = 0 := funext fun θ => Subtype.ext (h θ)
    exact hb (normalizedLinkParameter_unique v b 0 hparam (normalizedLinkParameter_zero_of_height_zero v hzeroV))

end

end Schauder.Analyticity
