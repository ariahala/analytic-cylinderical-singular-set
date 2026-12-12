import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Continuous chart coefficients act boundedly on geometric L² tests -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

open private momentCoverAtlas integral_eq_link_chart_sum from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments
open private LinkAtlas.isFiniteMeasure_riemannianVolume
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A finite collection of continuous chart covectors acts boundedly on the
order-zero geometric test jet. No agreement on chart overlaps is needed for
this estimate since the precompact cells partition the link. -/
theorem exists_bound_simonAngularCellValueFunctional
    {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (L : Fin D.count → Vec l → (Vec d →L[ℝ] ℝ))
    (hL : ∀ i, ContinuousOn (L i) (closedBall (D.center i) (D.radius i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : SmoothNormalSection A,
      |∑ i, ∫ x in simonPrecompactAngularCell D i,
          L i x ((η.val (A.param (D.index i) x)).val)| ≤
        C * ‖(smoothLinkSobolev A hs 0 η).val‖ := by
  classical
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let ρ (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  let K (i : Fin D.count) := closedBall (D.center i) (D.radius i)
  have hK (i : Fin D.count) : K i ⊆ (A.param (D.index i)).source := closedBall_subset_simonAngularSource D i
  have hcρ (i : Fin D.count) : ContinuousOn (ρ i) (K i) :=
    (A.continuousOn_chartDensity (D.index i)).mono (hK i)
  have hpρ (i : Fin D.count) (x : Vec l) (hx : x ∈ K i) : 0 < ρ i x :=
    Real.sqrt_pos.mpr (A.posDef_chartMetric (hK i hx)).det_pos
  choose B hB using fun i => (isCompact_closedBall (D.center i) (D.radius i)).exists_bound_of_continuousOn
    (((hcρ i).inv₀ (fun x hx => (hpρ i x hx).ne')).smul (hL i))
  let M := ∑ i, max 0 (B i)
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => le_max_left 0 (B i)
  have hb (i : Fin D.count) : B i ≤ M :=
    (le_max_right 0 (B i)).trans (Finset.single_le_sum (fun j _ => le_max_left 0 (B j)) (Finset.mem_univ _))
  have hML (i : Fin D.count) (x : Vec l) (hx : x ∈ K i) : ‖L i x‖ ≤ M * ρ i x := by
    have h := (hB i x hx).trans (hb i)
    change ‖(ρ i x)⁻¹ • L i x‖ ≤ M at h
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpρ i x hx).le)] at h
    exact (div_le_iff₀ (hpρ i x hx)).mp (by rwa [div_eq_inv_mul])
  let mass : ℝ := ∫ _ : Γ, (1 : ℝ) ∂A.riemannianVolume
  have hmass : 0 ≤ mass := integral_nonneg fun _ => zero_le_one
  refine ⟨M * Real.sqrt mass, mul_nonneg hM (Real.sqrt_nonneg _), ?_⟩
  intro η
  let F (θ : Γ) : ℝ := ‖(η.val θ).val‖
  let G (i : Fin D.count) (x : Vec l) := L i x ((η.val (A.param (D.index i) x)).val)
  have hF : Continuous F := (SmoothNormalSection.contMDiff_ambient A η).continuous.norm
  let C (i : Fin D.count) := simonPrecompactAngularCell D i
  have hCK (i : Fin D.count) : C i ⊆ K i := simonPrecompactAngularCell_subset_closedBall D i
  have hFc (i : Fin D.count) : ContinuousOn (fun x => F (A.param (D.index i) x)) (K i) :=
    hF.comp_continuousOn ((A.param (D.index i)).continuousOn.mono (hK i))
  have hGc (i : Fin D.count) : ContinuousOn (G i) (K i) :=
    (hL i).clm_apply (((η.property (D.index i) 0).continuousOn).mono (hK i))
  have hi (i : Fin D.count) :
      |∫ x in C i, G i x| ≤ M * ∫ x in C i, F (A.param (D.index i) x) * ρ i x := by
    calc
      _ ≤ ∫ x in C i, |G i x| := abs_integral_le_integral_abs
      _ ≤ ∫ x in C i, M * (F (A.param (D.index i) x) * ρ i x) := by
        apply setIntegral_mono_on
        · exact (((hGc i).abs.integrableOn_compact (isCompact_closedBall _ _))).mono_set (hCK i)
        · exact ((((hFc i).mul (hcρ i)).const_mul M).integrableOn_compact
            (isCompact_closedBall _ _)).mono_set (hCK i)
        · exact measurableSet_simonPrecompactAngularCell D i
        · intro x hx
          calc
            _ = ‖L i x ((η.val (A.param (D.index i) x)).val)‖ := rfl
            _ ≤ ‖L i x‖ * F (A.param (D.index i) x) := (L i x).le_opNorm _
            _ ≤ (M * ρ i x) * F (A.param (D.index i) x) :=
              mul_le_mul_of_nonneg_right (hML i x (hCK i hx)) (norm_nonneg _)
            _ = _ := by ring
      _ = _ := integral_const_mul _ _
  have hsum : (∑ i, ∫ x in C i, F (A.param (D.index i) x) * ρ i x) =
      ∫ θ, F θ ∂A.riemannianVolume := by
    let B' := momentCoverAtlas D
    rw [A.riemannianVolume_eq_for_other_atlas B', integral_eq_link_chart_sum B' F hF]
    rfl
  have hLp : MemLp F (ENNReal.ofReal 2) A.riemannianVolume :=
    hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := A.riemannianVolume)
    Real.HolderConjugate.two_two (f := fun _ : Γ => 1) (g := F)
    (Filter.Eventually.of_forall fun _ => zero_le_one)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (memLp_const 1) hLp
  have hL2 : (∫ θ, F θ ^ 2 ∂A.riemannianVolume) = ‖(smoothLinkSobolev A hs 0 η).val‖ ^ 2 :=
    (norm_sq_smoothLinkJet_zero A η _ (ae_smoothLinkSobolev A hs η)).symm
  have hL1 : (∫ θ, F θ ∂A.riemannianVolume) ≤ Real.sqrt mass * ‖(smoothLinkSobolev A hs 0 η).val‖ := by
    simp only [one_mul, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow] at hCS
    rw [hL2, Real.sqrt_sq (norm_nonneg _)] at hCS
    exact hCS
  calc
    _ ≤ ∑ i, |∫ x in C i, G i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, M * ∫ x in C i, F (A.param (D.index i) x) * ρ i x :=
      Finset.sum_le_sum fun i _ => hi i
    _ = M * ∫ θ, F θ ∂A.riemannianVolume := by rw [← Finset.mul_sum, hsum]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hL1 hM

end
end Schauder.Analyticity
