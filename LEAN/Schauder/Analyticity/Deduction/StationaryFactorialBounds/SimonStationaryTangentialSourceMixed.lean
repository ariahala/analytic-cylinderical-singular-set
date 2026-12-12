import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceHigher
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedNorms
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHolderBounds

/-! # Mixed source estimates for finite differences of every positive spatial order -/

namespace Schauder.Analyticity

open Metric Set TauCeti
open scoped NNReal ENNReal ContDiff
noncomputable section

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 2000
set_option maxHeartbeats 2000000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
local instance stationarySourceMixedArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationarySourceMixedArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

open private joint_pair_components from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedNorms

/-- Passing from the product range to the three manuscript source norms costs
one copy of the vector field's cylinder norm for each geometric component. -/
theorem cylMinimalYOn_mixedSourceRange_le {α : ℝ≥0} {R : ℝ}
    (f : Point n → SimonMixedSourceRange A k s) :
    cylMinimalYOn A k α 1 (cylinder n R) (fun p => (f p).1.val)
      (fun p => (f p).2.1) (fun p => (f p).2.2) ≤ 3*cylHolder α R f := by
  have h := joint_pair_components (u := f) (α := α) (R := R) le_rfl
  have h' := joint_pair_components h.2
  unfold cylMinimalYOn
  simp only [cylScaledHolderOn_one_cylinder]
  exact (add_le_add (add_le_add h.1 h'.1) h'.2).trans_eq (by ring)

/-- For the common flat physical jet function, one smallness scale and one
highest-order coefficient work for every positive order and all cylinder radii.
The finite remainder depends only on the old coordinate-jet bound on S. -/
theorem exists_mixedSource_higher_tangentialDiffQuot (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    {F : SimonMixedArguments A k n s → SimonMixedSourceRange A k s}
    (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hd : fderiv ℝ F 0 = 0) :
    ∃ (δ : ℝ≥0) (K : ℝ) (B : ℕ → ℝ), 0 < δ ∧ 0 < K ∧
      ∀ (α : ℝ≥0) (_ : 0 < α) {S : ℝ} (T : SimonWeakTranslationTrial A k n s S)
        (_ : ContDiffOn ℝ ∞ T.mixedArguments (cylinder n S)),
        T.mixedSeminorm α < (δ:ℝ≥0∞) →
        ∀ (m : ℕ) (_ : 0 < m) (P : ℝ≥0),
        (∀ o ≤ m, ∀ j : Fin o → Fin n,
          cylHolder α S (cylinderTangentialCoordinateDeriv o j T.mixedArguments) ≤ P) →
        ∀ (j : Fin m → Fin n) (i : Fin n) (t : ℝ) (_ : t ≠ 0) {R : ℝ},
        ‖t • EuclideanSpace.single i (1:ℝ)‖ + R ≤ S →
        let Δ := tangentialDiffQuot t (EuclideanSpace.single i (1:ℝ))
          (cylinderTangentialCoordinateDeriv m j (F ∘ T.mixedArguments))
        cylMinimalYOn A k α 1 (cylinder n R) (fun p => (Δ p).1.val)
          (fun p => (Δ p).2.1) (fun p => (Δ p).2.2) ≤
          ENNReal.ofReal (K*(T.mixedSeminorm α).toReal*
            (cylHolder α R (tangentialDiffQuot t (EuclideanSpace.single i (1:ℝ))
              (cylinderTangentialCoordinateDeriv m j T.mixedArguments))).toReal +
            6*stationarySourceJetRemainder m B (4*(P:ℝ))) := by
  let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  obtain ⟨r,C,L,hr,hC,hL,hN⟩ := exists_uniform_holderSubstitution ha hz hd
  let δ : ℝ≥0 := ⟨r/2,(half_pos hr).le⟩
  let B (o : ℕ) := (o.factorial:ℝ)*(C*L^o)
  refine ⟨δ,24*C,B,half_pos hr,by positivity,?_⟩
  intro α hα S T hT hsmall m hm P hP j i t ht R hfit Δ
  have hfin := hsmall.trans ENNReal.coe_lt_top
  let b := (T.mixedSeminorm α).toNNReal
  have hb : 2*(b:ℝ) < r := by
    have h := (ENNReal.toReal_lt_toReal hfin.ne ENNReal.coe_ne_top).2 hsmall
    change (T.mixedSeminorm α).toReal < r/2 at h
    change 2*(T.mixedSeminorm α).toReal < r
    linarith only [h]
  have hu := (T.cylHolder_mixedArguments_le α).trans_eq (ENNReal.coe_toNNReal hfin.ne).symm
  have h := cylHolder_tangentialDiffQuot_coordinateDeriv_comp_le hα hm j i T.mixedArguments F
    hT b P hu hP hC.le hb B (fun S => by
      obtain ⟨Q,hQa,_,he,hQB,hQd⟩ := hN α (JointCylinder n S)
      exact ⟨Q,hQa,he,hQB,hQd⟩) ht hfit
  apply (cylMinimalYOn_mixedSourceRange_le Δ).trans
  apply (mul_le_mul_of_nonneg_left h (by norm_num : 0 ≤ (3:ℝ≥0∞))).trans_eq
  rw [show (3:ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3)]
  congr 1
  change 3*(8*C*(b:ℝ)*_ + 2*_) = 24*C*(b:ℝ)*_ + 6*_
  ring

end
end Schauder.Analyticity
