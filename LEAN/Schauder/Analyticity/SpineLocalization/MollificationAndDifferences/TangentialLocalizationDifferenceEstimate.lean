import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationKernelChoice
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderData
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderEstimate
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationMixedFromNormalized
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedTensor
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedAdd

/-!
# The difference-quotient estimate of Lemma 2.11
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff ENat ENNReal NNReal

private theorem scaledHolder_tangentialRemainder_of_bound {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (α : ℝ≥0) (hα : 0 < α) (δ B : ℝ≥0) {ℓ ρ T I : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓδ : ℓ ≤ (δ : ℝ)) (hρ : 0 ≤ ρ) (hρδ : ρ ≤ (δ : ℝ))
    (K : Vec n → ℝ) (hK : Continuous K) (hKp : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall 0 ℓ, K a) = 1) (hConv : ℓ + T ≤ I)
    (D : Set (Point n)) (hD : D ⊆ cylinder n T)
    (f : Point n → E) (hf : cylHolder α I f ≤ (B : ℝ≥0∞)) :
    cylScaledHolderOn α ρ D (f - tangentialConvolve ℓ K f) ≤
      ((3 * B * δ ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_rpow]
  exact cylScaledHolderOn_tangentialRemainder_le α B hℓ hρ hℓδ hρδ K hK hKp hMass hConv hD hα hf

set_option maxHeartbeats 600000 in
private theorem scaledHolder_tangentialRemainder_sources {l d n s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (hα : 0 < α)
    (completeH : CompleteSpace (LinkSobolev A s))
    (complete₁ : CompleteSpace ↥(linkDegreeOneSubspace A k))
    (δ B : ℝ≥0) {ℓ T I : ℝ} (hℓ : 0 ≤ ℓ) (hℓδ : ℓ ≤ (δ : ℝ))
    (K : Vec n → ℝ) (hK : Continuous K) (hKp : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall 0 ℓ, K a) = 1) (hConv : ℓ + T ≤ I)
    (fH : Point n → LinkSobolev A s) (f₀ : Point n → Vec d)
    (f₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (hfH : cylHolder α I fH ≤ (B : ℝ≥0∞)) (hf₀ : cylHolder α I f₀ ≤ (B : ℝ≥0∞))
    (hf₁ : cylHolder α I f₁ ≤ (B : ℝ≥0∞)) :
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ (δ : ℝ) → ∀ D ⊆ cylinder n T,
      cylScaledHolderOn α ρ D (fH - tangentialConvolve ℓ K fH) ≤
        ((3 * B * δ ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) ∧
      cylScaledHolderOn α ρ D (f₀ - tangentialConvolve ℓ K f₀) ≤
        ((3 * B * δ ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) ∧
      cylScaledHolderOn α ρ D (f₁ - tangentialConvolve ℓ K f₁) ≤
        ((3 * B * δ ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) := by
  intro ρ hρ hρδ D hD
  have hH : cylScaledHolderOn α ρ D (fH - tangentialConvolve ℓ K fH) ≤
      ((3 * B * δ ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) :=
    @scaledHolder_tangentialRemainder_of_bound n (LinkSobolev A s)
      (linkSobolevSubspace A s).normedAddCommGroup (Submodule.normedSpace (linkSobolevSubspace A s)) completeH
      α hα δ B ℓ ρ T I hℓ hℓδ hρ hρδ K hK hKp hMass hConv D hD fH hfH
  have h₀ : cylScaledHolderOn α ρ D (f₀ - tangentialConvolve ℓ K f₀) ≤
      ((3 * B * δ ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) :=
    @scaledHolder_tangentialRemainder_of_bound n (Vec d) inferInstance inferInstance inferInstance
      α hα δ B ℓ ρ T I hℓ hℓδ hρ hρδ K hK hKp hMass hConv D hD f₀ hf₀
  have h₁ : cylScaledHolderOn α ρ D (f₁ - tangentialConvolve ℓ K f₁) ≤
      ((3 * B * δ ^ (α : ℝ) : ℝ≥0) : ℝ≥0∞) :=
    @scaledHolder_tangentialRemainder_of_bound n ↥(linkDegreeOneSubspace A k)
      (linkDegreeOneSubspace A k).normedAddCommGroup (Submodule.normedSpace (linkDegreeOneSubspace A k)) complete₁
      α hα δ B ℓ ρ T I hℓ hℓδ hρ hρδ K hK hKp hMass hConv D hD f₁ hf₁
  exact ⟨hH, h₀, h₁⟩

set_option maxHeartbeats 3200000 in
/-- Quantitative tangential localization for a signed difference quotient.
The constant is uniform in the atlas, radii, coordinate and signed step. -/
theorem proposition_2_11_difference_quotient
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
      ∀ (j : Fin n) (t : ℝ), 0 < |t| → |t| < (S - R) / 8 →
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
        X < ⊤ →
        let v : Vec n := EuclideanSpace.single j 1
        let ZH := tangentialDiffQuot t v zH
        let Z₀ := tangentialDiffQuot t v z₀
        let Z₁ := tangentialDiffQuot t v z₁
        let Y := cylMinimalYOn A k α 1 (cylinder n (S - (S - R) / 4))
          (tangentialDiffQuot t v fH) (tangentialDiffQuot t v f₀) (tangentialDiffQuot t v f₁)
        ∃ (U' : Point n → LinkTensorSobolev A 1 s)
          (M' : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
          (H' : Point n → LinkTensorSobolev A 2 s),
          (∀ p ∈ cylinder n R,
            has_cone_angular_blocks A hs₂ ZH (fun x => x.1⁻¹ • ZH x) p (U' p) (M' p) (H' p)) ∧
          cylMinimalXOn A k α 1 (cylinder n R) ZH Z₀ Z₁ U' M' H' ≤
            (C : ℝ≥0∞) * (Y + ENNReal.ofReal ((S - R)⁻¹) * X) := by
  intro k hs₂
  by_cases hα₁ : α < 1
  · obtain ⟨Cr, hCr⟩ := exists_localization_remainder_jet_bound l m n s hl hm hn hs Γ σ hσ₀ hσ₁ α hα hα₁
    obtain ⟨Ck, hCk⟩ := exists_tangentialLocalization_kernel n
    let D : ℝ≥0 := (↑(k + m : ℕ) : ℝ≥0) + 5
    let N : ℝ≥0 := (n : ℝ≥0) ^ 2 + 1
    let Cr' := D * Cr * (3 + N)
    let Ck' := 64 * Ck
    refine ⟨Cr' + Ck', ?_⟩
    intro A hA αsp hsp hαsp R S hR hRS hS j t ht htδ zH fH z₀ f₀ z₁ f₁ U M H
      hSys hBlocks hY X hX v ZH Z₀ Z₁ Y
    letI completeH : CompleteSpace (LinkSobolev A s) :=
      (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
    letI : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)) :=
      PiLp.normedSpace 2 ℝ _
    have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp (hA.1.2.1 θ.property)
    let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hsphere k
    letI complete₁ : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.complete ℝ _
    let δ := S - R
    let δn : ℝ≥0 := δ.toNNReal
    let ℓ := δ / 32
    let T := R + δ / 2
    let I := S - δ / 4
    have hδ : 0 < δ := sub_pos.mpr hRS
    have hδn : (δn : ℝ) = δ := Real.coe_toNNReal _ hδ.le
    have hδ₁ : S - R ≤ 1 := by linarith only [hR, hS]
    have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
    have hℓδ : ℓ ≤ δ := by dsimp [ℓ]; linarith only [hδ]
    have hv : ‖v‖ = 1 := EuclideanSpace.orthonormal_single.norm_eq_one j
    have htV : ‖t • v‖ = |t| := by rw [norm_smul, hv, mul_one, Real.norm_eq_abs]
    have ht₀ : t ≠ 0 := abs_ne_zero.mp (ne_of_gt ht)
    have hFit : ‖t • v‖ + I ≤ S := by rw [htV]; dsimp [I]; linarith only [htδ, hδ]
    have hConv : ℓ + T ≤ I := by dsimp [ℓ, T, I, δ]; linarith only [hRS]
    have hRT : R ≤ T := by dsimp [T]; linarith only [hδ]
    have hRI : ℓ + R ≤ I := (add_le_add (le_refl ℓ) hRT).trans hConv
    have hSmFit : ℓ + ‖t • v‖ + R ≤ S := by linarith only [hRI, hFit]
    have hSub : cylinder n R ⊆ cylinder n T :=
      prod_mono (Ioo_subset_Ioo le_rfl hRT) (Metric.ball_subset_ball hRT)
    obtain ⟨K, hKs, hEven, hPos, hSupp, hMass, hNorm⟩ := hCk hℓ
    have hK₂ : ContDiff ℝ 2 K := hKs.of_le (by decide)
    have hK₁ : ContDiff ℝ 1 K := hK₂.of_le (by norm_num)
    have hKp : ∀ a ∈ Metric.closedBall 0 ℓ, 0 ≤ K a := fun a _ => hPos a
    let fHt := tangentialDiffQuot t v fH
    let f₀t := tangentialDiffQuot t v f₀
    let f₁t := tangentialDiffQuot t v f₁
    have hY₀ : cylHolder α S fH + cylHolder α S f₀ + cylHolder α S f₁ < ⊤ := by
      simpa only [cylMinimalYOn, cylScaledHolderOn_one_cylinder] using hY
    obtain ⟨hYH0, hF₁⟩ := ENNReal.add_lt_top.mp hY₀
    obtain ⟨hFH, hF₀⟩ := ENNReal.add_lt_top.mp hYH0
    have hftH : cylHolder α I fHt < ⊤ := cylHolder_tangentialDiffQuot_lt_top α t v hFit hFH
    have hft₀ : cylHolder α I f₀t < ⊤ := cylHolder_tangentialDiffQuot_lt_top α t v hFit hF₀
    have hft₁ : cylHolder α I f₁t < ⊤ := cylHolder_tangentialDiffQuot_lt_top α t v hFit hF₁
    have hYt : cylHolder α I fHt + cylHolder α I f₀t + cylHolder α I f₁t = Y := by
      simp only [Y, cylMinimalYOn, cylScaledHolderOn_one_cylinder, I, δ, fHt, f₀t, f₁t]
    have hYfin : Y < ⊤ := by
      rw [← hYt]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hftH, hft₀⟩, hft₁⟩
    have hSysT := MinimalLinearSystemOn.tangentialDiffQuot A k (by dsimp [k]; omega)
      ht₀ v hFit hSys (uniformContinuousOn_of_cylHolder hα hF₀).continuousOn
      (cylSup_lt_top_of_cylHolder_lt_top hF₀) (uniformContinuousOn_of_cylHolder hα hF₁).continuousOn
      (cylSup_lt_top_of_cylHolder_lt_top hF₁)
    have hSysR := MinimalLinearSystemOn.convolve_remainder A hsphere k (by dsimp [k]; omega)
      hℓ.le K hK₂ hKp hMass hConv hSysT (uniformContinuousOn_of_cylHolder hα hftH).continuousOn
      (uniformContinuousOn_of_cylHolder hα hft₀).continuousOn (cylSup_lt_top_of_cylHolder_lt_top hft₀)
      (uniformContinuousOn_of_cylHolder hα hft₁).continuousOn (cylSup_lt_top_of_cylHolder_lt_top hft₁)
    let eH := tangentialDiffQuotRemainder ℓ K t v zH
    let e₀ := tangentialDiffQuotRemainder ℓ K t v z₀
    let e₁ := tangentialDiffQuotRemainder ℓ K t v z₁
    let gH := fHt - tangentialConvolve ℓ K fHt
    let g₀ := f₀t - tangentialConvolve ℓ K f₀t
    let g₁ := f₁t - tangentialConvolve ℓ K f₁t
    have hE : MinimalLinearSystemOn A k T eH gH e₀ g₀ e₁ g₁ := hSysR
    let F := 3 * Y.toNNReal
    let P := N * X.toNNReal
    have hYB := (ENNReal.coe_toNNReal hYfin.ne).trans hYt.symm
    have hYH : cylHolder α I fHt ≤ (Y.toNNReal : ℝ≥0∞) := by
      rw [hYB]
      exact le_self_add.trans le_self_add
    have hY₀ : cylHolder α I f₀t ≤ (Y.toNNReal : ℝ≥0∞) := by
      rw [hYB]
      exact le_add_self.trans le_self_add
    have hY₁ : cylHolder α I f₁t ≤ (Y.toNNReal : ℝ≥0∞) := by
      rw [hYB]
      exact le_add_self
    have hSrc := scaledHolder_tangentialRemainder_sources A k α hα completeH complete₁
      δn Y.toNNReal hℓ.le (hℓδ.trans_eq hδn.symm) K hK₂.continuous hKp hMass hConv
      fHt f₀t f₁t hYH hY₀ hY₁
    have hzH := contDiffOn_height_of_normalized hSys.highSmooth
    obtain ⟨hAnear, hAfar⟩ := localization_remainder_anchor_bounds A k α X.toNNReal j (R := T) (S := I) (T := S)
      ht₀ hδ hℓ.le hℓδ hConv (by simpa only [htV] using hFit) K hK₂.continuous hEven hKp hMass zH z₀ z₁ U M H
      hzH hSys.translationSmooth hSys.degreeOneSmooth (by rw [ENNReal.coe_toNNReal hX.ne])
    have hNear_le : (X.toNNReal : ℝ) * δ ^ (α : ℝ) ≤ ((P * δn ^ (α : ℝ) : ℝ≥0) : ℝ) := by
      simp only [P, NNReal.coe_mul, NNReal.coe_rpow, hδn]
      have hN : (1 : ℝ) ≤ N := by
        simp only [N, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_one]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left X.toNNReal.coe_nonneg hN)
        (Real.rpow_nonneg hδ.le _)
    have hFar_le : (n : ℝ) ^ 2 * (X.toNNReal : ℝ) * δ ^ (1 + (α : ℝ)) ≤
        ((P * δn ^ (1 + (α : ℝ)) : ℝ≥0) : ℝ) := by
      simp only [P, N, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_add, NNReal.coe_pow, NNReal.coe_natCast,
        NNReal.coe_one, hδn]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) X.toNNReal.coe_nonneg)
        (Real.rpow_nonneg hδ.le _)
    have hNear (p : Point n) (hp : p ∈ cylinder n T) :
        ‖eH p‖ ≤ ((P * δn ^ (α : ℝ) : ℝ≥0) : ℝ) ∧
          ‖e₀ p‖ ≤ ((P * δn ^ (α : ℝ) : ℝ≥0) : ℝ) ∧
          ‖p.1 • e₁ p‖ ≤ ((P * δn ^ (α : ℝ) : ℝ≥0) : ℝ) := by
      obtain ⟨a, b, c⟩ := hAnear p hp
      exact ⟨a.trans hNear_le, b.trans hNear_le, c.trans hNear_le⟩
    have hFar (p : Point n) (hp : p ∈ cylinder n T) :
        ‖p.1⁻¹ • eH p‖ ≤ ((P * δn ^ (1 + (α : ℝ)) : ℝ≥0) : ℝ) / p.1 ^ 2 ∧
          ‖e₀ p‖ ≤ ((P * δn ^ (1 + (α : ℝ)) : ℝ≥0) : ℝ) / p.1 ∧
          ‖e₁ p‖ ≤ ((P * δn ^ (1 + (α : ℝ)) : ℝ≥0) : ℝ) / p.1 ^ 2 := by
      obtain ⟨a, b, c⟩ := hAfar p hp
      have h₂ := div_le_div_of_nonneg_right hFar_le (sq_nonneg p.1)
      exact ⟨a.trans h₂, b.trans (div_le_div_of_nonneg_right hFar_le hp.1.1.le), c.trans h₂⟩
    have hPatchRadius : R + ((S - R).toNNReal : ℝ) / 2 = T := by
      change R + (δn : ℝ) / 2 = R + δ / 2
      rw [hδn]
    obtain ⟨Q, W, hQ, hW, hJR⟩ := hCr A hA αsp hsp hαsp (R := R) (S := S) hRS hδ₁ eH gH e₀ g₀ e₁ g₁ F P
      (by rw [hPatchRadius]; exact hE)
      (by rw [hPatchRadius]; exact hSrc) (by rw [hPatchRadius]; exact hNear) (by rw [hPatchRadius]; exact hFar)
    obtain ⟨Ur, Mr, Hr, hBr, hXr⟩ :=
      exists_cylMinimalXOn_le_of_normalized_jets A hsphere hs₂ k α hRT eH e₀ e₁ Q W
        hE.highSmooth hQ hW hJR
    let cH := tangentialConvolve ℓ K ZH
    let c₀ := tangentialConvolve ℓ K Z₀
    let c₁ := tangentialConvolve ℓ K Z₁
    let Uc := tangentialConvolve ℓ K (tangentialDiffQuot t v U)
    let Mc := tangentialConvolve ℓ K (tangentialDiffQuot t v M)
    let Hc := tangentialConvolve ℓ K (tangentialDiffQuot t v H)
    have hBc := has_cone_angular_blocks_tangentialConvolve_diffQuot A hsphere hs₂ k α hα ℓ K
      hK₂.continuous t v hSmFit (hzH.of_le (by norm_num)) hX hBlocks
    have hXc := cylMinimalXOn_tangentialConvolve_diffQuot_le A k α hα ℓ K hK₁ hSupp t v hSmFit
      hzH hSys.translationSmooth hSys.degreeOneSmooth hX
    have hC {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {z : Point n → E}
        (hz : ContDiffOn ℝ 2 z (cylinder n S)) :
        ContDiffOn ℝ 2 (tangentialConvolve ℓ K (tangentialDiffQuot t v z)) (cylinder n R) :=
      contDiffOn_tangentialConvolve ℓ K hK₂ hRI (contDiffOn_tangentialDiffQuot t v hFit hz)
    have heH := (contDiffOn_height_of_normalized hE.highSmooth).mono hSub
    have hcH : ContDiffOn ℝ 2 cH (cylinder n R) := hC (z := zH) hzH
    have hc₀ : ContDiffOn ℝ 2 c₀ (cylinder n R) := hC (z := z₀) hSys.translationSmooth
    have hc₁ : ContDiffOn ℝ 2 c₁ (cylinder n R) := hC (z := z₁) hSys.degreeOneSmooth
    have hSum := cylMinimalXOn_add_le A k α R (U := Ur) (V := Uc) (M := Mr) (N := Mc) (H := Hr) (J := Hc)
      heH hcH (hE.translationSmooth.mono hSub) hc₀ (hE.degreeOneSmooth.mono hSub) hc₁
    have eAdd {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (z : Point n → E) :
        tangentialDiffQuotRemainder ℓ K t v z + tangentialConvolve ℓ K (tangentialDiffQuot t v z) =
          tangentialDiffQuot t v z := sub_add_cancel _ _
    have hZHE : eH + cH = ZH := eAdd zH
    have hZ₀E : e₀ + c₀ = Z₀ := eAdd z₀
    have hZ₁E : e₁ + c₁ = Z₁ := eAdd z₁
    refine ⟨Ur + Uc, Mr + Mc, Hr + Hc, ?_, ?_⟩
    · intro p hp
      have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
      have h := has_cone_angular_blocks_add A hsphere hs₂
        ((heH.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by norm_num))
        ((hcH.contDiffAt (hOpen.mem_nhds hp)).differentiableAt (by norm_num))
        (hBr p hp) (hBc p hp)
      have hqEq : (fun x : Point n => x.1⁻¹ • eH x) + (fun x => x.1⁻¹ • cH x) =
          fun x => x.1⁻¹ • ZH x := by
        funext x
        change x.1⁻¹ • eH x + x.1⁻¹ • cH x = x.1⁻¹ • ZH x
        rw [← smul_add]
        exact congrArg (x.1⁻¹ • ·) (congrFun hZHE x)
      rwa [hZHE, hqEq] at h
    · change cylMinimalXOn A k α 1 (cylinder n R) (eH + cH) (e₀ + c₀) (e₁ + c₁)
        (Ur + Uc) (Mr + Mc) (Hr + Hc) ≤ _ at hSum
      rw [hZHE, hZ₀E, hZ₁E] at hSum
      let total := Y + ENNReal.ofReal δ⁻¹ * X
      have hRemainder : cylMinimalXOn A k α 1 (cylinder n R) eH e₀ e₁ Ur Mr Hr ≤
          (Cr' : ℝ≥0∞) * total := by
        refine hXr.trans ?_
        have hδinv : ((δn⁻¹ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal δ⁻¹ := by
          rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_inv, hδn]
        have hBudget : F + δn⁻¹ * P ≤ (3 + N) * (Y.toNNReal + δn⁻¹ * X.toNNReal) := by
          dsimp only [F, P]
          have hThree : 3 ≤ 3 + N := le_self_add
          have hN : N ≤ 3 + N := le_add_self
          calc
            _ ≤ (3 + N) * Y.toNNReal + δn⁻¹ * ((3 + N) * X.toNNReal) :=
              add_le_add (mul_le_mul_left hThree Y.toNNReal)
                (mul_le_mul_right (mul_le_mul_left hN X.toNNReal) δn⁻¹)
            _ = _ := by ring
        have h := mul_le_mul_right hBudget (D * Cr)
        change (((k + m : ℕ) : ℝ≥0∞) + 5) * ((Cr * (F + δn⁻¹ * P) : ℝ≥0) : ℝ≥0∞) ≤
          (Cr' : ℝ≥0∞) * total
        simpa only [Cr', D, total, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_natCast,
          ENNReal.coe_ofNat, ENNReal.coe_toNNReal hYfin.ne, ENNReal.coe_toNNReal hX.ne,
          hδinv, mul_assoc] using (ENNReal.coe_le_coe.mpr h)
      have hSmoothed : cylMinimalXOn A k α 1 (cylinder n R) cH c₀ c₁ Uc Mc Hc ≤
          (Ck' : ℝ≥0∞) * total := by
        refine hXc.trans ?_
        rw [hv, one_mul, hNorm]
        have h : ℓ⁻¹ * (Ck : ℝ) = (32 * Ck : ℝ≥0) * δ⁻¹ := by
          dsimp only [ℓ]
          simp only [NNReal.coe_mul, NNReal.coe_ofNat, inv_div]
          ring
        rw [h, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
        simp only [Ck', ENNReal.coe_mul, ENNReal.coe_ofNat]
        calc
          _ = (64 * (Ck : ℝ≥0∞)) * (ENNReal.ofReal δ⁻¹ * X) := by ring
          _ ≤ (64 * (Ck : ℝ≥0∞)) * total := mul_le_mul_right le_add_self _
      exact hSum.trans ((add_le_add hRemainder hSmoothed).trans_eq (by rw [← add_mul, ← ENNReal.coe_add]))
  · refine ⟨0, ?_⟩
    intro A hA αsp hsp hαsp
    exact (hα₁ (by exact_mod_cast ((lt_min_iff.mp hαsp).1.trans hσ₁))).elim

end Schauder.Analyticity
