import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialWordSuccessor

/-! # Finite-order induction for all coordinate words on interior cylinders -/

namespace Schauder.Analyticity
open Set
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 1600000

variable {l d n k s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
local instance stationaryInductionArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryInductionArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

private theorem exists_common_word_bound
    {T : SimonWeakTranslationTrial A k n s 1} {f : Point n → SimonMixedSourceRange A k s}
    {α : ℝ≥0} {S : ℝ} (m : ℕ)
    (H : ∀ o ≤ m, ∀ w : Fin o → Fin n, Nonempty (StationaryTangentialWord T f α o w S)) :
    ∃ P : ℝ≥0, ∀ o ≤ m, ∀ w : Fin o → Fin n,
      cylHolder α S (cylinderTangentialCoordinateDeriv o w T.mixedArguments) ≤ (P:ℝ≥0∞) := by
  classical
  let I := (o : Fin (m+1)) × (Fin o.val → Fin n)
  let V (a : I) := (H a.1 (Nat.le_of_lt_succ a.1.isLt) a.2).some
  obtain ⟨P,hP⟩ := Finite.bddAbove_range (fun a : I => ((V a).trial.mixedSeminorm α).toNNReal)
  refine ⟨P,?_⟩
  intro o ho w
  let a : I := ⟨⟨o,Nat.lt_succ_of_le ho⟩,w⟩
  let W := V a
  have h := cylHolder_congr α S W.arguments_eq
  refine h.symm.trans_le ((W.trial.cylHolder_mixedArguments_le α).trans ?_)
  rw [← ENNReal.coe_toNNReal W.finite_X.ne]
  exact ENNReal.coe_le_coe.mpr (hP (mem_range_self a))

/-- On a fixed larger cylinder the lower-order bounds can be collected over
finitely many coordinate words. Shrinking the cylinder once at each
induction step constructs every differentiated stationary equation. -/
theorem stationaryTangentialWords_finite
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α ≤ 1)
    (sphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s) (hk : 2 ≤ k)
    {T : SimonWeakTranslationTrial A k n s 1} {f : Point n → SimonMixedSourceRange A k s}
    (hu : ContDiffOn ℝ ∞ T.mixedArguments (cylinder n 1)) (hf : ContDiffOn ℝ ∞ f (cylinder n 1))
    (zero : ∀ S : ℝ, 1/2 ≤ S → S < 1 → ∀ j : Fin 0 → Fin n,
      ∃ (W : StationaryTangentialWord T f α 0 j S) (q P μ L : ℝ),
        W.trial.HasNestedDifferenceBound α q P ∧ HasWordSourceDifferenceBound W μ L)
    (higher : ∀ (m : ℕ), 0 < m → ∀ S : ℝ, 1/2 ≤ S → S < 1 → ∀ P : ℝ≥0,
      (∀ o ≤ m, ∀ j : Fin o → Fin n,
        cylHolder α S (cylinderTangentialCoordinateDeriv o j T.mixedArguments) ≤ (P:ℝ≥0∞)) →
      ∀ (j : Fin m → Fin n) (W : StationaryTangentialWord T f α m j S),
        ∃ q P μ L : ℝ, W.trial.HasNestedDifferenceBound α q P ∧ HasWordSourceDifferenceBound W μ L) :
    ∀ (m : ℕ) {R : ℝ}, 1/2 ≤ R → R < 1 → ∀ j : Fin m → Fin n,
      Nonempty (StationaryTangentialWord T f α m j R) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro R hR hR₁ j
    cases m with
    | zero =>
      obtain ⟨W,_⟩ := zero R hR hR₁ j
      exact ⟨W⟩
    | succ m =>
      let S := (R+1)/2
      have hRS : R < S := by dsimp [S]; linarith
      have hS : S < 1 := by dsimp [S]; linarith
      have hhalf := hR.trans hRS.le
      have H (o : ℕ) (ho : o ≤ m) (w : Fin o → Fin n) :=
        ih o (Nat.lt_succ_of_le ho) hhalf hS w
      have candidate : ∃ (W : StationaryTangentialWord T f α m (Fin.tail j) S) (q P μ L : ℝ),
          W.trial.HasNestedDifferenceBound α q P ∧ HasWordSourceDifferenceBound W μ L := by
        by_cases hm : m = 0
        · subst m
          exact zero S hhalf hS (Fin.tail j)
        · obtain ⟨P,hP⟩ := exists_common_word_bound m H
          obtain ⟨W⟩ := H m le_rfl (Fin.tail j)
          obtain ⟨q,P₁,μ,L,hn,hs⟩ := higher m (Nat.pos_of_ne_zero hm) S hhalf hS P hP _ W
          exact ⟨W,q,P₁,μ,L,hn,hs⟩
      obtain ⟨W,q,P,μ,L,hn,hs⟩ := candidate
      have sub : cylinder n S ⊆ cylinder n 1 :=
        prod_mono (Ioo_subset_Ioo le_rfl hS.le) (Metric.ball_subset_ball hS.le)
      obtain ⟨V,_⟩ := W.exists_succ sphere hs₂ hk hα hα₁ hR hRS hS.le (hu.mono sub) (hf.mono sub) hn hs (j 0)
      simpa only [Fin.cons_self_tail] using (show Nonempty _ from ⟨V⟩)

end
end Schauder.Analyticity
