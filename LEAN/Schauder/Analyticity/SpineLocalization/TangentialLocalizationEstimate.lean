import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDifferenceEstimate
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationWeakSourceDerivative
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationMixedLimit
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPhysicalDerivativeLimit
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationHighLimit

/-!
# Lemma 2.11: localization in the spine variables
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

set_option maxHeartbeats 1500000 in
/-- Lemma 2.11, with one constant for the signed difference quotient and
the axial derivative. The latter uses the continuous representative of
the weak axial derivative of the source. -/
theorem proposition_2_11_proved
    (l m n s : ℕ) (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hs : (l : ℝ) / 2 + 2 < (s : ℝ))
    (Γ : Set (Vec (l + 1 + m))) (σ : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (α : ℝ≥0) (hα : 0 < α) :
    let k := l + 1
    let hs₂ : 2 ≤ s := by
      by_contra! h
      have h' : (s : ℝ) ≤ 1 := by exact_mod_cast (show s ≤ 1 by omega)
      linarith only [hs, h', Nat.cast_nonneg (α := ℝ) l]
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas l Γ), is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A k αsp → (α : ℝ) < min σ αsp →
      ∀ {R S : ℝ}, 1 / 2 ≤ R → R < S → S ≤ 1 →
      ∀ (zH fH : Point n → LinkSobolev A s) (z₀ f₀ : Point n → Vec (k + m))
        (z₁ f₁ : Point n → ↥(linkDegreeOneSubspace A k))
        (U : Point n → LinkTensorSobolev A 1 s)
        (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
        (H : Point n → LinkTensorSobolev A 2 s),
        MinimalLinearSystemOn A k S zH fH z₀ f₀ z₁ f₁ →
        (∀ p ∈ cylinder n S,
          has_cone_angular_blocks A hs₂ zH (fun x => x.1⁻¹ • zH x) p (U p) (M p) (H p)) →
        cylMinimalYOn A k α 1 (cylinder n S) fH f₀ f₁ < ⊤ →
        let X := cylMinimalXOn A k α 1 (cylinder n S) zH z₀ z₁ U M H
        X < ⊤ → ∀ j : Fin n,
        let v : Vec n := EuclideanSpace.single j 1
        let loss := ENNReal.ofReal ((S - R)⁻¹) * X
        let bound (ZH : Point n → LinkSobolev A s) (Z₀ : Point n → Vec (k + m))
            (Z₁ : Point n → ↥(linkDegreeOneSubspace A k)) (Y : ℝ≥0∞) :=
          ∃ (U' : Point n → LinkTensorSobolev A 1 s)
            (M' : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
            (H' : Point n → LinkTensorSobolev A 2 s),
            (∀ p ∈ cylinder n R, is_high_link_section A k (ZH p) ∧
              has_cone_angular_blocks A hs₂ ZH (fun x => x.1⁻¹ • ZH x) p (U' p) (M' p) (H' p)) ∧
            cylMinimalXOn A k α 1 (cylinder n R) ZH Z₀ Z₁ U' M' H' ≤ (C : ℝ≥0∞) * (Y + loss)
        (∀ t : ℝ, 0 < |t| → |t| < (S - R) / 8 →
          bound (tangentialDiffQuot t v zH) (tangentialDiffQuot t v z₀) (tangentialDiffQuot t v z₁)
            (cylMinimalYOn A k α 1 (cylinder n (S - (S - R) / 4))
              (tangentialDiffQuot t v fH) (tangentialDiffQuot t v f₀) (tangentialDiffQuot t v f₁))) ∧
        (∀ (fHt : Point n → LinkSobolev A s) (f₀t : Point n → Vec (k + m))
          (f₁t : Point n → ↥(linkDegreeOneSubspace A k)),
          let Ω : TopologicalSpace.Opens (Point n) := ⟨cylinder n S, isOpen_Ioo.prod Metric.isOpen_ball⟩
          TauCeti.HasWeakLineDerivOn volume Ω fH fHt (0, v) →
          TauCeti.HasWeakLineDerivOn volume Ω f₀ f₀t (0, v) →
          TauCeti.HasWeakLineDerivOn volume Ω f₁ f₁t (0, v) →
          let Y := cylMinimalYOn A k α 1 (cylinder n S) fHt f₀t f₁t
          Y < ⊤ → bound (dirDeriv (tangentDir j) zH) (dirDeriv (tangentDir j) z₀)
            (dirDeriv (tangentDir j) z₁) Y) := by
  intro k hs₂
  obtain ⟨C, hC⟩ := proposition_2_11_difference_quotient l m n s hl hm hn hs Γ σ hσ₀ hσ₁ α hα
  refine ⟨20 * C, ?_⟩
  intro A hA αsp hsp hαsp R S hR hRS hS zH fH z₀ f₀ z₁ f₁ U M H hSys hBlocks hY X hX j v loss bound
  have hC' (t : ℝ) (ht : 0 < |t|) (hsmall : |t| < (S - R) / 8) :=
    hC A hA αsp hsp hαsp hR hRS hS j t ht hsmall zH fH z₀ f₀ z₁ f₁ U M H hSys hBlocks hY hX
  constructor
  · intro t ht hsmall
    obtain ⟨U', M', H', hA', hX'⟩ := hC' t ht hsmall
    refine ⟨U', M', H', fun p hp => ⟨?_, hA' p hp⟩, hX'.trans ?_⟩
    · have hfit : ‖t • v‖ + R ≤ S := by
        rw [norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one j, mul_one, Real.norm_eq_abs]
        linarith only [hsmall, hRS]
      exact is_high_link_section_tangentialDiffQuot A k v hfit (fun x hx => (hSys.high x hx).1) p hp
    · exact mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_mul_of_one_le_left zero_le (by norm_num))) _
  · intro fHt f₀t f₁t Ω hWeakH hWeak₀ hWeak₁ Y hYt
    have hOrig : cylHolder α S fH + cylHolder α S f₀ + cylHolder α S f₁ < ⊤ := by
      simpa only [cylMinimalYOn, cylScaledHolderOn_one_cylinder] using hY
    have hDeriv : cylHolder α S fHt + cylHolder α S f₀t + cylHolder α S f₁t < ⊤ := by
      simpa only [Y, cylMinimalYOn, cylScaledHolderOn_one_cylinder] using hYt
    obtain ⟨hOrigH₀, hOrig₁⟩ := ENNReal.add_lt_top.mp hOrig
    obtain ⟨hOrigH, hOrig₀⟩ := ENNReal.add_lt_top.mp hOrigH₀
    obtain ⟨hDerivH₀, hDeriv₁⟩ := ENNReal.add_lt_top.mp hDeriv
    obtain ⟨hDerivH, hDeriv₀⟩ := ENNReal.add_lt_top.mp hDerivH₀
    have hCont {E : Type} [NormedAddCommGroup E] {f : Point n → E}
        (hf : cylHolder α S f < ⊤) : ContinuousOn f (cylinder n S) :=
      (uniformContinuousOn_of_cylHolder hα hf).continuousOn
    have hFtH := hasAxialDerivativeOn_of_hasWeakLineDerivOn hWeakH (hCont hOrigH) (hCont hDerivH)
    have hFt₀ := hasAxialDerivativeOn_of_hasWeakLineDerivOn hWeak₀ (hCont hOrig₀) (hCont hDeriv₀)
    have hFt₁ := hasAxialDerivativeOn_of_hasWeakLineDerivOn hWeak₁ (hCont hOrig₁) (hCont hDeriv₁)
    have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp (hA.1.2.1 θ.property)
    let : CompleteSpace (LinkSobolev A s) :=
      (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
    let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hsphere k
    let : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.complete ℝ _
    have hα₁ : α ≤ 1 := by exact_mod_cast ((lt_min_iff.mp hαsp).1.trans hσ₁).le
    let t (i : ℕ) := (S - R) / 16 * (1 / ((i : ℝ) + 1))
    have hd : 0 < S - R := sub_pos.mpr hRS
    have ht (i : ℕ) : 0 < t i := by dsimp [t]; positivity
    have ht₁ (i : ℕ) : t i ≤ (S - R) / 16 := by
      have hi : 0 < (i : ℝ) + 1 := by positivity
      apply mul_le_of_le_one_right (by positivity)
      exact (div_le_iff₀ hi).mpr (by simp only [one_mul]; linarith only [Nat.cast_nonneg (α := ℝ) i])
    have ht₀ : Tendsto t atTop (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun i => (ht i).ne'⟩
      simpa only [t, mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((S - R) / 16)
    have hv (i : ℕ) : ‖t i • v‖ = t i := by
      rw [norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one j, mul_one, Real.norm_of_nonneg (ht i).le]
    have hfit (i : ℕ) : ‖t i • v‖ + R ≤ S := by rw [hv]; linarith only [ht₁ i, hd]
    have hfitF (i : ℕ) : ‖t i • v‖ + (S - (S - R) / 4) ≤ S := by
      rw [hv]; linarith only [ht₁ i, hd]
    let B₀ := (C : ℝ≥0∞) * (2 * Y + loss)
    have hB₀ : B₀ < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.mpr ⟨?_, ?_⟩)
      · exact ENNReal.mul_lt_top (by norm_num) hYt
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hX
    let B := B₀.toNNReal
    let qH (i : ℕ) := tangentialDiffQuot (t i) v zH
    let q₀ (i : ℕ) := tangentialDiffQuot (t i) v z₀
    let q₁ (i : ℕ) := tangentialDiffQuot (t i) v z₁
    have hQ (i : ℕ) : ∃ U' M' H',
        (∀ p ∈ cylinder n R, has_cone_angular_blocks A hs₂ (qH i) (fun x => x.1⁻¹ • qH i x) p
          (U' p) (M' p) (H' p)) ∧
        cylMinimalXOn A k α 1 (cylinder n R) (qH i) (q₀ i) (q₁ i) U' M' H' ≤ (B : ℝ≥0∞) := by
      have hsmall : |t i| < (S - R) / 8 := by
        rw [abs_of_pos (ht i)]; linarith only [ht₁ i, hd]
      obtain ⟨Ui, Mi, Hi, hAi, hXi⟩ := hC' (t i) (abs_pos.mpr (ht i).ne') hsmall
      refine ⟨Ui, Mi, Hi, hAi, hXi.trans ?_⟩
      rw [show (B : ℝ≥0∞) = B₀ from ENNReal.coe_toNNReal hB₀.ne]
      apply mul_le_mul_right
      exact add_le_add (cylMinimalYOn_tangentialDiffQuot_le_of_hasAxialDerivativeOn A α
        (ht i).ne' v (hfitF i) hFtH hFt₀ hFt₁ hYt) le_rfl
    choose Uq Mq Hq hAq hXq using hQ
    have hTerms (i : ℕ) := cylMinimalXOn_summands_le A k α R (hXq i)
    have hzH := contDiffOn_height_of_normalized hSys.highSmooth
    obtain ⟨_, hGh, hJh⟩ := contDiffOn_axialDerivative_of_quotient_jet_bounds v ht₀ hfit hzH
      hRS.le α B hα hα₁ 0
      (fun i => by simpa only [pow_zero, one_smul] using
        (cylHolder_fst_le α R (cylGradient (qH i)) (Uq i)).trans (hTerms i).2.1)
      (fun i => by simpa only [pow_zero, one_smul] using
        (cylHolder_fst_le α R (weightedHessian (qH i))
          (fun p => WithLp.toLp 2 (Mq i p, WithLp.toLp 2 (Mq i p, Hq i p)))).trans (hTerms i).2.2.1)
    obtain ⟨_, hG₀, hJ₀⟩ := contDiffOn_axialDerivative_of_quotient_jet_bounds v ht₀ hfit hSys.translationSmooth
      hRS.le α B hα hα₁ 0 (fun i => by simpa only [pow_zero, one_smul] using (hTerms i).2.2.2.1)
      (fun i => by simpa only [pow_zero, one_smul] using (hTerms i).2.2.2.2.1)
    obtain ⟨_, hG₁, hJ₁⟩ := contDiffOn_axialDerivative_of_quotient_jet_bounds v ht₀ hfit hSys.degreeOneSmooth
      hRS.le α B hα hα₁ 1 (fun i => by
        simp only [pow_one]
        change cylHolder α R (rCylGradient (q₁ i)) ≤ (B : ℝ≥0∞)
        exact (hTerms i).2.2.2.2.2.2.1)
      (fun i => by
        simp only [pow_one]
        change cylHolder α R (rSqCylHessian (q₁ i)) ≤ (B : ℝ≥0∞)
        exact (hTerms i).2.2.2.2.2.2.2)
    have hSub : cylinder n R ⊆ cylinder n S :=
      prod_mono (Ioo_subset_Ioo le_rfl hRS.le) (Metric.ball_subset_ball hRS.le)
    have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
    have hVal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Point n → E}
        (hz : ContDiffOn ℝ 2 z (cylinder n S)) (p : Point n) (hp : p ∈ cylinder n R) :=
      tendsto_tangentialDiffQuot_sequence_at v ht₀
        ((hz.contDiffAt (hOpen.mem_nhds (hSub hp))).differentiableAt (by norm_num))
    obtain ⟨U', M', H', hA', hX'⟩ := exists_cylMinimalXOn_le_of_tendsto_jets A hsphere hs₂ k α R B
      qH (dirDeriv (0, v) zH) q₀ (dirDeriv (0, v) z₀) q₁ (dirDeriv (0, v) z₁) Uq Mq Hq hAq hXq
      (hVal hzH) hGh hJh hG₀ hJ₀ (hVal hSys.degreeOneSmooth) hG₁ hJ₁
    refine ⟨U', M', H', fun p hp => ⟨?_, hA' p hp⟩, hX'.trans ?_⟩
    · exact is_high_link_section_of_tendsto A k (hVal hzH p hp) (Eventually.of_forall fun i =>
        is_high_link_section_tangentialDiffQuot A k v (hfit i) (fun x hx => (hSys.high x hx).1) p hp)
    ·
      rw [show (B : ℝ≥0∞) = B₀ from ENNReal.coe_toNNReal hB₀.ne]
      dsimp only [B₀]
      rw [ENNReal.coe_mul, ENNReal.coe_ofNat]
      calc
        10 * ((C : ℝ≥0∞) * (2 * Y + loss)) ≤ 10 * ((C : ℝ≥0∞) * (2 * Y + 2 * loss)) :=
          mul_le_mul_right (mul_le_mul_right (add_le_add (le_refl _) (by rw [two_mul]; exact le_self_add)) _) _
        _ = 20 * (C : ℝ≥0∞) * (Y + loss) := by ring

end Schauder.Analyticity
