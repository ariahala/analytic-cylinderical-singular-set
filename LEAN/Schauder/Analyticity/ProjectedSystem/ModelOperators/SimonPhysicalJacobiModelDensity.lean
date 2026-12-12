import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiRecovery
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen

/-! # Scalar representatives of the three Jacobi currents at positive radius -/

namespace Schauder.Analyticity
open Set
open scoped InnerProductSpace ContDiff
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {K V : Set (Point n)}

open private testHeightL2_contDiff from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen

/-- The ambient continuous representative of a fixed smooth normal test section. -/
def simonJacobiFixedField (A : LinkAtlas l Γ) (η : SmoothNormalSection A) : C(Γ,Vec d) := by
  letI := A.chartedSpace
  exact ⟨_, (SmoothNormalSection.contMDiff_ambient A η).continuous⟩

/-- Weighted divergence density tested in a fixed translation direction. -/
def simonTranslationModelDensity (u : SimonCompactJacobiTest A hs k K) (a : Vec d) (p : Point n) :=
  p.1^(k-2) * ⟪simonTranslationGramOperator A hs (p.1 • translationOp k u.translation p),a⟫_ℝ

/-- Weighted divergence-minus-source density tested in a fixed label direction. -/
def simonLabelModelDensity (u : SimonCompactJacobiTest A hs k K) (b : linkDegreeOneSubspace A k) (p : Point n) :=
  p.1^(k-1) * ⟪p.1^2 • degreeOneOp k u.label p,b⟫_ℝ

/-- Weighted high divergence-minus-source density tested against a fixed angular section. -/
def simonHighModelDensity (u : SimonCompactJacobiTest A hs k K) (η : SmoothNormalSection A) (p : Point n) :=
  let H := fun q => (smoothLinkSobolev A hs 0 (u.height q)).val
  let J := (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (u.height p))).val
  p.1^(k-2) * ⟪p.1 • (translationOp k H p - (p.1^2)⁻¹ • J),(smoothLinkSobolev A hs 0 η).val⟫_ℝ

private theorem continuousOn_radialDriftOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point n → E} (hf : ContDiff ℝ 2 f) (c : ℝ) (hr : ∀ p ∈ V, 0 < p.1) :
    ContinuousOn (fun p => dirDeriv (radialDir n) (dirDeriv (radialDir n) f) p +
      (c / p.1) • dirDeriv (radialDir n) f p +
      ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) f) p) V := by
  have hd (e : Point n) : ContDiff ℝ 1 (dirDeriv e f) :=
    (hf.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hdd (e : Point n) : Continuous (dirDeriv e (dirDeriv e f)) :=
    ((hd e).continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((hdd _).continuousOn.add ((continuousOn_const.div continuous_fst.continuousOn
    (fun p hp => (hr p hp).ne')).smul (hd _).continuous.continuousOn)).add
    ((continuous_finsetSum _ fun i _ => hdd (tangentDir i)).continuousOn)

/-- Each tested density is continuous on the positive cylinder. Angular
self-adjointness puts the angular derivatives on the fixed high test. -/
theorem continuousOn_simonJacobiModelDensities (u : SimonCompactJacobiTest A hs k K)
    (a : Vec d) (b : linkDegreeOneSubspace A k) (η : SmoothNormalSection A)
    (hr : ∀ p ∈ V, 0 < p.1) :
    ContinuousOn (simonTranslationModelDensity u a) V ∧
    ContinuousOn (simonLabelModelDensity u b) V ∧ ContinuousOn (simonHighModelDensity u η) V := by
  let H := fun p => (smoothLinkSobolev A hs 0 (u.height p)).val
  let W := (smoothLinkSobolev A hs 0 η).val
  let J := fun z => (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs z)).val
  have hH : ContDiff ℝ 2 H := testHeightL2_contDiff A hs u 2
  have ht : ContinuousOn (translationOp k u.translation) V :=
    continuousOn_radialDriftOp (u.smoothTranslation.of_le (by simp)) _ hr
  have hb : ContinuousOn (degreeOneOp k u.label) V :=
    continuousOn_radialDriftOp (u.smoothLabel.of_le (by simp)) _ hr
  have hh : ContinuousOn (translationOp k H) V := continuousOn_radialDriftOp hH _ hr
  refine ⟨(continuous_fst.pow _).continuousOn.mul (((simonTranslationGramOperator A hs).continuous.comp_continuousOn
    (continuous_fst.continuousOn.smul ht)).inner continuousOn_const),
    (continuous_fst.pow _).continuousOn.mul (((continuous_fst.pow _).continuousOn.smul hb).inner continuousOn_const),?_⟩
  have hself (p : Point n) : ⟪J (u.height p),W⟫_ℝ = ⟪H p,J η⟫_ℝ := by
    simp only [J,H,W,inner_smoothLinkSobolev_zero]
    exact A.integral_inner_shiftedJacobi_eq hs 0 (u.height p) η _ _
      (A.exists_shiftedJacobi_smoothSection hs 0 (u.height p)).choose_spec
      (A.exists_shiftedJacobi_smoothSection hs 0 η).choose_spec
  have he (p : Point n) : simonHighModelDensity u η p = p.1^(k-2) *
      (p.1 * (⟪translationOp k H p,W⟫_ℝ - (p.1^2)⁻¹ * ⟪H p,J η⟫_ℝ)) := by
    change _ * ⟪_ • (_ - _ • J (u.height p)),W⟫_ℝ = _
    rw [real_inner_smul_left,inner_sub_left,real_inner_smul_left,hself]
  change ContinuousOn (fun p => simonHighModelDensity u η p) V
  simp_rw [he]
  exact (continuous_fst.pow _).continuousOn.mul (continuous_fst.continuousOn.mul
    ((hh.inner continuousOn_const).sub (((continuous_fst.pow 2).continuousOn.inv₀
      (fun p hp => pow_ne_zero _ (hr p hp).ne')).mul (hH.continuous.continuousOn.inner continuousOn_const))))

end
end Schauder.Analyticity
