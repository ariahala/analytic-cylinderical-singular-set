import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialInduction
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialWord
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialInterior

/-! # Finite-order tangential regularity of the stationary unit slice -/

namespace Schauder.Analyticity
open Set Metric Module
open scoped ENNReal NNReal ContDiff Topology
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 2400000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
local instance stationaryPhysicalArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryPhysicalArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

/-- The open-cylinder smoothness of the common source follows from analyticity
at zero and the small mixed norm. -/
theorem exists_stationarySource_interior_radius (sphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {F : SimonMixedArguments A k n s → SimonMixedSourceRange A k s}
    (ha : AnalyticAt ℝ F 0) : ∃ δ : ℝ≥0, 0 < δ ∧ ∀ {b : ℝ} (T : SimonWeakTranslationTrial A k n s b)
      (α : ℝ≥0), T.mixedSeminorm α < (δ:ℝ≥0∞) → ContDiffOn ℝ ∞ T.mixedArguments (cylinder n b) →
      ContDiffOn ℝ ∞ (F ∘ T.mixedArguments) (cylinder n b) := by
  let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A sphere k
  let : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨r,hr,hball⟩ := ha.exists_ball_analyticOnNhd
  refine ⟨⟨r,hr.le⟩,hr,?_⟩
  intro b T α hX hu p hp
  have hsup : cylSup b T.mixedArguments ≤ T.mixedSeminorm α := le_self_add.trans (T.cylHolder_mixedArguments_le α)
  have hsup' := hsup.trans_lt hX
  have hnorm := (norm_le_toReal_cylSup (hsup'.trans ENNReal.coe_lt_top) hp).trans_lt
    ((ENNReal.toReal_lt_toReal (hsup'.trans ENNReal.coe_lt_top).ne ENNReal.coe_ne_top).2 hsup')
  change ‖T.mixedArguments p‖ < r at hnorm
  have ha' : AnalyticAt ℝ F (T.mixedArguments p) := hball _ (by simpa using hnorm)
  exact ha'.contDiffAt.comp_contDiffWithinAt p (hu p hp)

private def zeroWord {α : ℝ≥0} (T : SimonWeakTranslationTrial A k n s 1)
    (hc : T.HasCanonicalAngular) (f : Point n → SimonMixedSourceRange A k s)
    (h : MinimalLinearSystemOn A k 1 T.height (fun p => (f p).1.val) T.center (fun p => (f p).2.1)
      T.label (fun p => (f p).2.2)) (hX : T.mixedSeminorm α < ⊤)
    (hY : cylMinimalYOn A k α 1 (cylinder n 1) (fun p => (f p).1.val)
      (fun p => (f p).2.1) (fun p => (f p).2.2) < ⊤)
    {S : ℝ} (hS : S ≤ 1) (j : Fin 0 → Fin n) : StationaryTangentialWord T f α 0 j S where
  trial := T.restrictTrial hS
  canonical := fun p hp => hc p ((prod_mono (Ioo_subset_Ioo le_rfl hS) (Metric.ball_subset_ball hS)) hp)
  height_eq := rfl
  center_eq := rfl
  label_eq := rfl
  arguments_eq := fun _ _ => rfl
  equation := h.mono_radius hS
  finite_X := (T.mixedSeminorm_restrictTrial_le hS α).trans_lt hX
  finite_Y := (cylMinimalYOn_mono_radius A k α hS _ _ _).trans_lt hY

/-- Finite-order bootstrap for the same analytic jet function selected by
stationarity. Every word satisfies the differentiated physical equations and
has finite mixed norm on every interior cylinder. -/
theorem exists_stationaryFiniteOrder_scale {α : ℝ≥0} (hα : 0 < α) (hα₁ : α ≤ 1) {C : ℝ≥0}
    (hC : ControlsTangentialDifferences A k n s α C) (sphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs₂ : 2 ≤ s) (hk : 2 ≤ k)
    {F : SimonMixedArguments A k n s → SimonMixedSourceRange A k s}
    (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hd : fderiv ℝ F 0 = 0) (K₀ : ℝ) (hK₀ : 0 < K₀) :
    ∃ (δ : ℝ≥0) (c : ℝ), 0 < δ ∧ 0 ≤ c ∧
    ∀ (T : SimonWeakTranslationTrial A k n s 1), T.HasCanonicalAngular →
      ContDiffOn ℝ ∞ T.mixedArguments (cylinder n 1) → ∀ {B : ℝ}, 0 ≤ B →
      T.mixedSeminorm α ≤ ENNReal.ofReal B → ENNReal.ofReal B < (δ:ℝ≥0∞) → c*B ≤ 1/4 →
      let f := F ∘ T.mixedArguments
      MinimalLinearSystemOn A k 1 T.height (fun p => (f p).1.val) T.center (fun p => (f p).2.1)
        T.label (fun p => (f p).2.2) →
      cylMinimalYOn A k α 1 (cylinder n 1) (fun p => (f p).1.val) (fun p => (f p).2.1)
        (fun p => (f p).2.2) < ⊤ →
      (∀ (t : ℝ) (e : Vec n) {I : ℝ}, ‖t • e‖ + I ≤ 1 →
        cylMinimalYOn A k α 1 (cylinder n I) (tangentialDiffQuot t e (fun p => (f p).1.val))
          (tangentialDiffQuot t e (fun p => (f p).2.1)) (tangentialDiffQuot t e (fun p => (f p).2.2)) ≤
          ENNReal.ofReal (K₀*(T.mixedSeminorm α).toReal*(cylHolder α I (tangentialDiffQuot t e T.mixedArguments)).toReal)) →
      ContDiffOn ℝ ∞ f (cylinder n 1) ∧ ∀ m {R : ℝ}, 1/2 ≤ R → R < 1 → ∀ j : Fin m → Fin n,
        Nonempty (StationaryTangentialWord T f α m j R) := by
  obtain ⟨δ,K,hδ,hK,higher⟩ := exists_stationaryWord_difference_step hα hC sphere ha hz hd
  obtain ⟨η,hη,hsmooth⟩ := exists_stationarySource_interior_radius sphere ha
  refine ⟨min δ η, (C:ℝ)*max K₀ K,lt_min hδ hη,mul_nonneg C.coe_nonneg (hK₀.le.trans (le_max_left _ _)),?_⟩
  intro T hc hu B hB hX hlim hsmall f hsys hY hdiff
  have small (x : ℝ≥0) (hx : min δ η ≤ x) := hlim.trans_le (ENNReal.coe_le_coe.mpr hx)
  have coeff {x : ℝ} (hx : x ≤ max K₀ K) : (C:ℝ)*x*B ≤ 1/4 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx C.coe_nonneg) hB).trans hsmall
  have hfin := hX.trans_lt ENNReal.ofReal_lt_top
  have hf := hsmooth T α (hX.trans_lt (small η (min_le_right _ _))) hu
  refine ⟨hf,stationaryTangentialWords_finite hα hα₁ sphere hs₂ hk hu hf ?_ ?_⟩
  · intro S _ hS j
    let W := zeroWord T hc f hsys hfin hY hS.le j
    have wX : W.trial.mixedSeminorm α ≤ ENNReal.ofReal B := (T.mixedSeminorm_restrictTrial_le hS.le α).trans hX
    have src : HasWordSourceDifferenceBound W (K₀*B) 0 := by
      intro i t _ I fit e f'
      have h := hdiff t e (fit.trans hS.le)
      apply h.trans
      rw [ENNReal.ofReal_mul (mul_nonneg hK₀.le ENNReal.toReal_nonneg),ENNReal.ofReal_zero,add_zero]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hX).trans_eq (ENNReal.toReal_ofReal hB)) hK₀.le))
        (ENNReal.ofReal_toReal_le.trans (W.trial.cylHolder_diffQuot_mixedArguments_le sphere α t e fit))
    exact ⟨W,_,_,_,_,hC.nested_of_source W.trial W.canonical sphere _ _ _ W.equation W.finite_Y wX
      hB (mul_nonneg hK₀.le hB) (le_refl 0) (by simpa [mul_assoc] using coeff (le_max_left _ _)) src,src⟩
  · intro m hm S _ hS P hP j W
    obtain ⟨L,P₁,_,_,src,hn⟩ := higher T hS.le hu hB hX (small δ (min_le_left _ _))
      (coeff (le_max_right _ _)) m hm P hP j W
    exact ⟨_,_,_,_,hn,src⟩

end
end Schauder.Analyticity
