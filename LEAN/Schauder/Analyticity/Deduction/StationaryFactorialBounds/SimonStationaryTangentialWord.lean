import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialRecurrence
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceMixed
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialWordData

/-! # Signed recurrence for a differentiated physical equation -/

namespace Schauder.Analyticity
open Set
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {b : ℝ}
local instance stationaryWordArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryWordArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

theorem EqOn.cylHolder_tangentialDiffQuot_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S I : ℝ} {u w : Point n → E} (h : EqOn u w (cylinder n S))
    (α : ℝ≥0) (t : ℝ) (e : Vec n) (fit : ‖t • e‖ + I ≤ S) :
    cylHolder α I (tangentialDiffQuot t e u) = cylHolder α I (tangentialDiffQuot t e w) := by
  have sub : cylinder n I ⊆ cylinder n S :=
    let hi := (le_add_of_nonneg_left (norm_nonneg _)).trans fit
    prod_mono (Ioo_subset_Ioo le_rfl hi) (Metric.ball_subset_ball hi)
  have hm := mapsTo_spineRescale_cylinder (t • e) zero_lt_one (by simpa only [one_mul] using fit)
  exact cylHolder_congr α I (fun p hp => by
    simp only [tangentialDiffQuot,h (sub hp),h (hm hp)])

/-- For every positive coordinate order the coefficient multiplying the
outer unknown is the same. The remainder uses only the already bounded
jet orders. The source is the actual differentiated flat analytic map. -/
theorem exists_stationaryWord_difference_step {α : ℝ≥0} (hα : 0 < α)
    {C : ℝ≥0} (hC : ControlsTangentialDifferences A k n s α C) (sphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {F : SimonMixedArguments A k n s → SimonMixedSourceRange A k s}
    (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hd : fderiv ℝ F 0 = 0) :
    ∃ (δ : ℝ≥0) (K : ℝ), 0 < δ ∧ 0 < K ∧
    ∀ {b S : ℝ} (T : SimonWeakTranslationTrial A k n s b) (_ : S ≤ b)
      (_ : ContDiffOn ℝ ∞ T.mixedArguments (cylinder n b)) {B : ℝ}, 0 ≤ B →
      T.mixedSeminorm α ≤ ENNReal.ofReal B → ENNReal.ofReal B < (δ:ℝ≥0∞) → (C:ℝ)*K*B ≤ 1/4 →
    ∀ (m : ℕ), 0 < m → ∀ (P : ℝ≥0),
      (∀ o ≤ m, ∀ w : Fin o → Fin n, cylHolder α S (cylinderTangentialCoordinateDeriv o w T.mixedArguments) ≤ P) →
    ∀ (j : Fin m → Fin n) (W : StationaryTangentialWord T (F ∘ T.mixedArguments) α m j S),
      ∃ L P₁ : ℝ, 0 ≤ L ∧ 0 ≤ P₁ ∧ HasWordSourceDifferenceBound W (K*B) L ∧
        W.trial.HasNestedDifferenceBound α ((C:ℝ)*K*B) P₁ := by
  obtain ⟨δ,K,J,hδ,hK,higher⟩ := exists_mixedSource_higher_tangentialDiffQuot sphere ha hz hd
  refine ⟨δ,K,hδ,hK,?_⟩
  intro b S T hSb hSmooth B hB hX hδB hsmall m hm P hP j W
  let Q := T.restrictTrial hSb
  let B' := (W.trial.mixedSeminorm α).toReal
  let L := max (6*stationarySourceJetRemainder m J (4*(P:ℝ))) 0
  have L₀ : 0 ≤ L := le_max_right _ _
  have B'₀ : 0 ≤ B' := ENNReal.toReal_nonneg
  have hQ := (T.mixedSeminorm_restrictTrial_le hSb α).trans hX
  have hQ' := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hQ).trans_eq (ENNReal.toReal_ofReal hB)
  have sub : cylinder n S ⊆ cylinder n b :=
    prod_mono (Ioo_subset_Ioo le_rfl hSb) (Metric.ball_subset_ball hSb)
  have hHigher := higher α hα Q (hSmooth.mono sub) (hQ.trans_lt hδB) m hm P hP j
  have hW : W.trial.mixedSeminorm α ≤ ENNReal.ofReal B' := (ENNReal.ofReal_toReal W.finite_X.ne).symm.le
  have hSource : HasWordSourceDifferenceBound W (K*B) L := by
    intro i t ht I fit e f'
    have hSrc := hHigher i t (abs_pos.mp ht) fit
    have heq := EqOn.cylHolder_tangentialDiffQuot_eq W.arguments_eq α t e fit
    have hArg := (heq.symm.trans_le (W.trial.cylHolder_diffQuot_mixedArguments_le sphere α t e fit))
    apply hSrc.trans
    refine (ENNReal.ofReal_le_ofReal (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ' hK.le) ENNReal.toReal_nonneg)
      (le_max_left (6*stationarySourceJetRemainder m J (4*(P:ℝ))) 0))).trans ?_
    rw [ENNReal.ofReal_add (by positivity) L₀, ENNReal.ofReal_mul (mul_nonneg hK.le hB)]
    exact add_le_add (mul_le_mul_right (ENNReal.ofReal_toReal_le.trans hArg) _) le_rfl
  refine ⟨L,2*B'+(C:ℝ)*(B'+L),L₀,by positivity,hSource,?_⟩
  rw [mul_assoc]
  exact hC.nested_of_source W.trial W.canonical sphere _ _ _ W.equation W.finite_Y hW B'₀
    (mul_nonneg hK.le hB) L₀ (by simpa only [mul_assoc] using hsmall) hSource

end
end Schauder.Analyticity
