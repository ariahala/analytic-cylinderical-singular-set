import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCoefficientLocalization
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCoefficientNorm
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceMajorant
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialWordData

/-! # The nested-cylinder recurrence for the factorial coefficients of the stationary system -/

namespace Schauder.Analyticity
open Set
open scoped ENNReal NNReal ContDiff BigOperators
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 2200000
variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
local instance stationaryCoefficientArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryCoefficientArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

theorem SimonWeakTranslationTrial.tangentialCoefficient_lt_top {b r : ℝ} (T : SimonWeakTranslationTrial A k n s b)
    {f : Point n → SimonMixedSourceRange A k s} (α : ℝ≥0) (o : ℕ)
    (hw : ∀ j : Fin o → Fin n, Nonempty (StationaryTangentialWord T f α o j r)) :
    T.tangentialCoefficient α o r < ⊤ := by
  classical
  let W (j : Fin o → Fin n) := (hw j).some
  obtain ⟨P,hP⟩ := Finite.bddAbove_range (fun j => ((W j).trial.mixedSeminorm α).toNNReal)
  refine lt_of_le_of_lt (iSup_le fun j => ?_) (ENNReal.coe_lt_top (r := P))
  rw [← (W j).norm_eq,← ENNReal.coe_toNNReal (W j).finite_X.ne]
  exact ENNReal.coe_le_coe.mpr (hP (mem_range_self j))

/-- Write the order-p analytic source remainder in terms of the measured
coefficients on the outer cylinder. -/
def stationaryCoefficientRemainder (C Λ : ℝ) (N : ℕ → ℝ) (p : ℕ) : ℝ :=
  (p.factorial:ℝ)*∑ ν ∈ Finset.range (p-1), (C*Λ^(ν+2))*
    orderedCompositionSum (fun i => N i / (i.factorial:ℝ)) (ν+2) p

/-- The actual coordinate maxima obey the manuscript's N_p recurrence.
All constants precede the quantification over orders and radii. -/
def SimonWeakTranslationTrial.HasFactorialCoefficientRecurrence
    (T : SimonWeakTranslationTrial A k n s 1) (α : ℝ≥0) (B K C₀ Λ D : ℝ) : Prop :=
  (∀ (p : ℕ) {R : ℝ}, 1/2 ≤ R → R < 1 → T.tangentialCoefficient α p R < ⊤) ∧
  ∀ (m : ℕ) {r R : ℝ}, 1/2 ≤ r → r < R → R < 1 →
    let N (i : ℕ) := (T.tangentialCoefficient α i R).toReal
    (T.tangentialCoefficient α (m+1) r).toReal ≤
      D*(K*B*N (m+1) + stationaryCoefficientRemainder C₀ Λ N (m+1) + (R-r)⁻¹*N m)

theorem exists_stationaryCoefficient_scale {α : ℝ≥0} (hα : 0 < α) {D : ℝ≥0}
    (hD : ControlsTangentialDerivative A k n s α D) (sphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {F : SimonMixedArguments A k n s → SimonMixedSourceRange A k s}
    (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0) (hd : fderiv ℝ F 0 = 0) :
    ∃ (δ : ℝ≥0) (K C Λ : ℝ), 0 < δ ∧ 0 < K ∧ 0 < C ∧ 0 < Λ ∧
    ∀ (T : SimonWeakTranslationTrial A k n s 1), ContDiffOn ℝ ∞ T.mixedArguments (cylinder n 1) →
      ∀ {B : ℝ}, 0 ≤ B → T.mixedSeminorm α ≤ ENNReal.ofReal B → ENNReal.ofReal B < (δ:ℝ≥0∞) →
      let f := F ∘ T.mixedArguments
      ContDiffOn ℝ ∞ f (cylinder n 1) →
      (∀ o {R : ℝ}, 1/2 ≤ R → R < 1 → ∀ j : Fin o → Fin n, Nonempty (StationaryTangentialWord T f α o j R)) →
      T.HasFactorialCoefficientRecurrence α B K C Λ D := by
  obtain ⟨δ,K,C,Λ,hδ,hK,hC,hΛ,hMaj⟩ := exists_mixedSource_coordinateDeriv_majorant sphere ha hz hd
  refine ⟨δ,K,C,Λ,hδ,hK,hC,hΛ,?_⟩
  intro T hu B hB hX hlim f hf words
  have fin (o : ℕ) {R : ℝ} (hr : 1/2 ≤ R) (hR : R < 1) :=
    T.tangentialCoefficient_lt_top α o (words o hr hR)
  refine ⟨fun o _ hr hR => fin o hr hR,?_⟩
  intro m r R hr hrR hR N
  have half := hr.trans hrR.le
  let a (o : ℕ) := N o / (o.factorial:ℝ)
  have ha₀ (o : ℕ) : 0 ≤ a o := div_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hrem : 0 ≤ stationaryCoefficientRemainder C Λ N (m+1) :=
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (mul_nonneg hC.le (pow_nonneg hΛ.le _)) (orderedCompositionSum_nonneg ha₀ _ _)))
  let Q := T.restrictTrial hR.le
  have sub : cylinder n R ⊆ cylinder n 1 :=
    prod_mono (Ioo_subset_Ioo le_rfl hR.le) (Metric.ball_subset_ball hR.le)
  have qX : Q.mixedSeminorm α ≤ ENNReal.ofReal B := (T.mixedSeminorm_restrictTrial_le hR.le α).trans hX
  have aq (o : ℕ) (j : Fin o → Fin n) : cylHolder α R (cylinderTangentialCoordinateDeriv o j T.mixedArguments) ≤
      T.tangentialCoefficient α o R := by
    obtain ⟨W⟩ := words o half hR j
    exact (cylHolder_congr α R W.arguments_eq).symm.trans_le ((W.trial.cylHolder_mixedArguments_le α).trans
      (W.norm_eq.trans_le (le_iSup (fun j => stationaryArgumentsNorm α R
        (cylinderTangentialCoordinateDeriv o j T.mixedArguments)) j)))
  have lows (o : ℕ) (_ : o < m+1) (_ : 0 < o) (j : Fin o → Fin n) :
      cylHolder α R (cylinderTangentialCoordinateDeriv o j T.mixedArguments) ≤ ENNReal.ofReal ((o.factorial:ℝ)*a o) := by
    have hpos : (o.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr o.factorial_ne_zero
    rw [show (o.factorial:ℝ)*a o = N o by dsimp [a]; field_simp,ENNReal.ofReal_toReal (fin o half hR).ne]
    exact aq o j
  have hmaj := hMaj α hα Q (hu.mono sub) (qX.trans_lt hlim) (m+1) (Nat.succ_pos _) a ha₀ lows
  have qB := (ENNReal.toReal_mono ENNReal.ofReal_ne_top qX).trans_eq (ENNReal.toReal_ofReal hB)
  have x (o : ℕ) : 0 ≤ N o := ENNReal.toReal_nonneg
  have loss₀ := mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hrR).le) (x m)
  have main₀ := add_nonneg (mul_nonneg (mul_nonneg hK.le hB) (x (m+1))) hrem
  have bound : T.tangentialCoefficient α (m+1) r ≤
      ENNReal.ofReal ((D:ℝ)*(K*B*N (m+1)+stationaryCoefficientRemainder C Λ N (m+1)+(R-r)⁻¹*N m)) := by
    apply iSup_le
    intro j
    obtain ⟨V⟩ := words (m+1) hr (hrR.trans hR) j
    obtain ⟨W⟩ := words m half hR (Fin.tail j)
    obtain ⟨V'⟩ := words (m+1) half hR j
    let g := cylinderTangentialCoordinateDeriv m (Fin.tail j) f
    have hloc := hD hr hrR hR.le W.trial V.trial V.canonical (j 0)
      (by rw [W.height_eq]; exact V.height_eq) (by rw [W.center_eq]; exact V.center_eq)
      (by rw [W.label_eq]; exact V.label_eq) g
      ((contDiffOn_cylinderTangentialCoordinateDeriv (cylinderOpens n R).isOpen (hf.mono sub) _ _).of_le (by simp))
      W.equation W.finite_Y W.finite_X V'.finite_Y
    have src := hmaj j ((aq _ j).trans_lt (fin _ half hR))
    have hsrc : stationarySourceNorm A k α R (dirDeriv (tangentDir (j 0)) g) ≤
        ENNReal.ofReal (K*B*N (m+1)+stationaryCoefficientRemainder C Λ N (m+1)) :=
      src.trans (ENNReal.ofReal_le_ofReal (add_le_add (mul_le_mul
        (mul_le_mul_of_nonneg_left qB hK.le)
        (ENNReal.toReal_mono (fin _ half hR).ne (aq _ j)) ENNReal.toReal_nonneg (mul_nonneg hK.le hB)) le_rfl))
    have ws : W.trial.mixedSeminorm α ≤ ENNReal.ofReal (N m) := by
      rw [W.norm_eq,ENNReal.ofReal_toReal (fin m half hR).ne]
      exact le_iSup (fun j => stationaryArgumentsNorm α R (cylinderTangentialCoordinateDeriv m j T.mixedArguments)) _
    rw [← V.norm_eq]
    refine hloc.trans ((mul_le_mul_right (add_le_add hsrc (mul_le_mul_right ws _)) _).trans_eq ?_)
    rw [ENNReal.ofReal_mul D.coe_nonneg,ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_add main₀ loss₀,
      ENNReal.ofReal_mul (inv_nonneg.mpr (sub_pos.mpr hrR).le)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top bound).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg D.coe_nonneg (add_nonneg main₀ loss₀)))

end
end Schauder.Analyticity
