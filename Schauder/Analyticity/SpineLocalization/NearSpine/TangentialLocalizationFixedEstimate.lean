import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationAngularBlocks
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationHigh
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJets
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationNorms
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakDegreeOne
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTranslation
import Schauder.Proposition210Proof

/-!
# Proposition 2.10 on a cylinder centered at the spine
-/

namespace Schauder.Analyticity

open Set
open scoped ContDiff ENNReal NNReal

private theorem high_section_smul {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (k : ℕ) {z : LinkSobolev A s}
    (hz : is_high_link_section A k z) (a : ℝ) :
    is_high_link_section A k (a • z) := by
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) z) = _ at hz
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) (a • z)) = _
  have h : lowerLinkJet A (Nat.zero_le s) (a • z) = a • lowerLinkJet A (Nat.zero_le s) z := by
    rw [← lowerLinkSobolevCLM_val, map_smul, Submodule.coe_smul, lowerLinkSobolevCLM_val]
  rw [h, linkHighProjection_smul, hz]

private theorem cylSup_comp_lt_top_of_mapsTo {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {R S : ℝ} {T : Point n → Point n} (hT : MapsTo T (cylinder n R) (cylinder n S))
    (u : Point n → E) (hu : cylSup S u < ⊤) : cylSup R (u ∘ T) < ⊤ := by
  refine lt_of_le_of_lt ?_ hu
  unfold cylSup
  exact iSup_le fun p => le_iSup_of_le ⟨T p, hT p.property⟩ le_rfl

private theorem cylScaledHolderOn_eq_of_pullback {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ≥0) (R : ℝ) {u v : Point n → E}
    (h : EqOn v (u ∘ spineRescale y₀ ρ) (cylinder n R)) :
    cylScaledHolderOn α ρ (spineRescale y₀ ρ '' cylinder n R) u = cylHolder α R v :=
  (cylHolder_spineRescale y₀ hρ α R u).symm.trans (cylHolder_congr α R h).symm

private theorem anchor_spineRescale {n : ℕ} {E₀ E₁ E₂ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (y₀ : Vec n) {ρ : ℝ} (hρ : 0 < ρ)
    (zH : Point n → E₀) (z0 : Point n → E₁) (z1 : Point n → E₂) :
    let T := spineRescale y₀ ρ
    let O := T '' cylinder n 1
    cylSup 1 (fun p => ρ⁻¹ • zH (T p)) + cylSup 1 (fun p => ρ⁻¹ • z0 (T p)) +
      cylSup 1 (fun p => p.1 • z1 (T p)) =
      ENNReal.ofReal (ρ⁻¹) * (cylSupOn O zH + cylSupOn O z0 + cylSupOn O (fun p => p.1 • z1 p)) := by
  intro T O
  have hr : (fun p : Point n => p.1 • z1 (T p)) =
      fun p : Point n => ρ⁻¹ • ((fun x : Point n => x.1 • z1 x) ∘ T) p := by
    funext p
    change p.1 • z1 (T p) = ρ⁻¹ • ((ρ * p.1) • z1 (T p))
    rw [smul_smul, inv_mul_cancel_left₀ hρ.ne']
  rw [hr]
  change cylSup 1 (fun p => ρ⁻¹ • (zH ∘ T) p) + cylSup 1 (fun p => ρ⁻¹ • (z0 ∘ T) p) +
    cylSup 1 (fun p => ρ⁻¹ • ((fun x : Point n => x.1 • z1 x) ∘ T) p) = _
  simp only [T, O, cylSup_smul, cylSup_spineRescale y₀ hρ,
    Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_add]

set_option maxHeartbeats 800000 in
/-- Rescale Proposition 2.10 to the radius-`ρ` cylinder at `(0,y₀)`,
contained in a cylinder on which the equations hold. The eight jet norms
on its half-cylinder use `ρ ^ α` on increments, and the lower-order
term on the right is multiplied by `ρ⁻¹`. -/
theorem proposition_2_10_spineRescale (k m : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (Γ : Set (Vec (k + m))) (n : ℕ) (hn : 1 ≤ n)
    (σS : ℝ) (hσS₀ : 0 < σS) (hσS₁ : σS < 1)
    (s : ℕ) (hs : ((k : ℝ) - 1) / 2 + 2 < (s : ℝ))
    (α : ℝ≥0) (hα : 0 < α) :
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas (k - 1) Γ),
      is_minimal_cone_link A →
      ∀ (αsp : ℝ), is_spectral_exponent A k αsp →
        (α : ℝ) < min σS αsp →
        ∀ (y₀ : Vec n) {ρ S : ℝ}, 0 < ρ → ‖y₀‖ + ρ ≤ S →
        ∀ (zH : Point n → LinkSobolev A s)
          (z0 : Point n → Vec (k + m))
          (z1 : Point n → ↥(linkDegreeOneSubspace A k))
          (fH : Point n → LinkSobolev A s)
          (f0 : Point n → Vec (k + m))
          (f1 : Point n → ↥(linkDegreeOneSubspace A k)),
          let T := spineRescale y₀ ρ
          let O := T '' cylinder n 1
          let D := T '' cylinder n (1 / 2)
          let q := fun p : Point n => p.1⁻¹ • zH p
          (∀ p ∈ cylinder n S,
            is_high_link_section A k (zH p) ∧ is_high_link_section A k (fH p)) →
          ContDiffOn ℝ 2 q (cylinder n S) →
          cylSup S q < ⊤ →
          ContDiffOn ℝ 2 z0 (cylinder n S) →
          cylSup S z0 < ⊤ →
          ContDiffOn ℝ 2 z1 (cylinder n S) →
          cylSup S z1 < ⊤ →
          (∀ p ∈ cylinder n S, ∃ u : LinkSobolev A (s + 2),
            agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q p) ∧
            has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
              (p.1 • translationOp k zH p - fH p)) →
          (∀ p ∈ cylinder n S, translationOp k z0 p = p.1⁻¹ • f0 p) →
          (∀ p ∈ cylinder n S, degreeOneOp k z1 p = (p.1 ^ 2)⁻¹ • f1 p) →
          translation_weak_on k S z0 f0 →
          degree_one_weak_on k S z1 f1 →
          let Y := cylScaledHolderOn α ρ O fH + cylScaledHolderOn α ρ O f0 +
            cylScaledHolderOn α ρ O f1
          Y < ⊤ →
          let anchor := cylSupOn O zH + cylSupOn O z0 + cylSupOn O (fun p => p.1 • z1 p)
          let hs₂ : 2 ≤ s := by
            by_contra h
            have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
            have hsR : (s : ℝ) ≤ 1 := by
              have h' : s ≤ 1 := by omega
              exact_mod_cast h'
            linarith
          ∃ (U : Point n → LinkTensorSobolev A 1 s)
            (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
            (H : Point n → LinkTensorSobolev A 2 s),
            (∀ p ∈ D, has_cone_angular_blocks A hs₂ zH q p (U p) (M p) (H p)) ∧
            (let gradH := fun p => WithLp.toLp 2 (cylGradient zH p, U p)
             let hessH := fun p => WithLp.toLp 2
               (weightedHessian zH p,
                 WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))
             cylScaledHolderOn α ρ D q + cylScaledHolderOn α ρ D gradH +
               cylScaledHolderOn α ρ D hessH +
               cylScaledHolderOn α ρ D (cylGradient z0) +
               cylScaledHolderOn α ρ D (weightedHessian z0) +
               cylScaledHolderOn α ρ D z1 + cylScaledHolderOn α ρ D (rCylGradient z1) +
               cylScaledHolderOn α ρ D (rSqCylHessian z1) ≤
                 (C : ℝ≥0∞) * (Y + ENNReal.ofReal (ρ⁻¹) * anchor)) := by
  obtain ⟨C, hC⟩ := proposition_2_10_proved k m hk hm Γ n hn σS hσS₀ hσS₁ s hs α hα
  refine ⟨C, ?_⟩
  intro A hA αsp hsp hαsp y₀ ρ S hρ hfit zH z0 z1 fH f0 f1 T O D q
    hHigh hq hqBound hz0 hz0Bound hz1 hz1Bound hHEq h0Eq h1Eq h0Weak h1Weak
    Y hY anchor hs₂
  let zHr := fun p => ρ⁻¹ • zH (T p)
  let z0r := fun p => ρ⁻¹ • z0 (T p)
  let z1r := z1 ∘ T
  let qr := fun p : Point n => p.1⁻¹ • zHr p
  have hqr : qr = q ∘ T := by
    funext p
    change p.1⁻¹ • (ρ⁻¹ • zH (T p)) = (ρ * p.1)⁻¹ • zH (T p)
    rw [smul_smul, mul_inv_rev]
  have hfit₁ : ‖y₀‖ + ρ * 1 ≤ S := by simpa only [mul_one] using hfit
  have hmap : MapsTo T (cylinder n 1) (cylinder n S) :=
    mapsTo_spineRescale_cylinder y₀ hρ hfit₁
  have hmapHalf : MapsTo T (cylinder n (1 / 2)) (cylinder n S) :=
    mapsTo_spineRescale_cylinder y₀ hρ (by linarith only [hfit, hρ])
  have hT : ContDiff ℝ 2 T := by
    change ContDiff ℝ 2 (fun p : Point n => (ρ * p.1, y₀ + ρ • p.2))
    fun_prop
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hHighr : ∀ p ∈ cylinder n 1,
      is_high_link_section A k (zHr p) ∧ is_high_link_section A k ((fH ∘ T) p) := by
    intro p hp
    have h := hHigh (T p) (hmap hp)
    exact ⟨high_section_smul A k h.1 ρ⁻¹, h.2⟩
  have hqrSmooth : ContDiffOn ℝ 2 qr (cylinder n 1) := by
    rw [hqr]
    exact hq.comp hT.contDiffOn hmap
  have hqrBound : cylSup 1 qr < ⊤ := by
    rw [hqr]
    exact cylSup_comp_lt_top_of_mapsTo hmap q hqBound
  have hz0r : ContDiffOn ℝ 2 z0r (cylinder n 1) :=
    (hz0.comp hT.contDiffOn hmap).const_smul ρ⁻¹
  have hz0rBound : cylSup 1 z0r < ⊤ := by
    change cylSup 1 (fun p => ρ⁻¹ • (z0 ∘ T) p) < ⊤
    rw [cylSup_smul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (cylSup_comp_lt_top_of_mapsTo hmap z0 hz0Bound)
  have hz1r : ContDiffOn ℝ 2 z1r (cylinder n 1) := hz1.comp hT.contDiffOn hmap
  have hz1rBound : cylSup 1 z1r < ⊤ := cylSup_comp_lt_top_of_mapsTo hmap z1 hz1Bound
  have hHEqr := high_jacobi_equation_spineRescale A k y₀ zH fH hρ hfit₁ hq hHEq
  have h0Eqr : ∀ p ∈ cylinder n 1, translationOp k z0r p = p.1⁻¹ • (f0 ∘ T) p := by
    intro p hp
    have hTmem := hOpen.mem_nhds (hmap hp)
    exact translationOp_spineRescale_eq_source k y₀ hρ.ne' hp.1.1.ne'
      (hz0.contDiffAt hTmem) (h0Eq (T p) (hmap hp))
  have h1Eqr : ∀ p ∈ cylinder n 1, degreeOneOp k z1r p = (p.1 ^ 2)⁻¹ • (f1 ∘ T) p := by
    intro p hp
    have hTmem := hOpen.mem_nhds (hmap hp)
    exact degreeOneOp_spineRescale_eq_source k y₀ hρ.ne' hp.1.1.ne'
      (hz1.contDiffAt hTmem) (h1Eq (T p) (hmap hp))
  have h0Weakr : translation_weak k z0r (f0 ∘ T) :=
    (translation_weak_on_one k _ _).mp (translation_weak_on_spineRescale k y₀ hρ hfit₁ h0Weak)
  have h1Weakr : degree_one_weak k z1r (f1 ∘ T) :=
    (degree_one_weak_on_one k _ _).mp (degree_one_weak_on_spineRescale k y₀ hρ hfit₁ h1Weak)
  have hYeq : cylHolder α 1 (fH ∘ T) + cylHolder α 1 (f0 ∘ T) +
      cylHolder α 1 (f1 ∘ T) = Y := by
    simp only [T, Y, O, cylHolder_spineRescale y₀ hρ]
  have hYfinite : cylHolder α 1 (fH ∘ T) + cylHolder α 1 (f0 ∘ T) +
      cylHolder α 1 (f1 ∘ T) < ⊤ := by
    rw [hYeq]
    exact hY
  obtain ⟨Ur, Mr, Hr, hBlocks, hEstimate⟩ :=
    hC A hA αsp hsp hαsp zHr z0r z1r (fH ∘ T) (f0 ∘ T) (f1 ∘ T)
      hHighr hqrSmooth hqrBound hz0r hz0rBound hz1r hz1rBound
      hHEqr h0Eqr h1Eqr h0Weakr h1Weakr hYfinite
  have hzH : ContDiffOn ℝ 2 zH (cylinder n S) := by
    refine (contDiff_fst.contDiffOn.smul hq).congr ?_
    intro p hp
    change zH p = p.1 • (p.1⁻¹ • zH p)
    rw [smul_smul, mul_inv_cancel₀ hp.1.1.ne', one_smul]
  have hInv : Function.LeftInverse (Function.invFun T) T :=
    Function.leftInverse_invFun (spineRescale_injective y₀ hρ)
  let U := Ur ∘ Function.invFun T
  let M := Mr ∘ Function.invFun T
  let H := Hr ∘ Function.invFun T
  have hU (p : Point n) : U (T p) = Ur p := congrArg Ur (hInv p)
  have hM (p : Point n) : M (T p) = Mr p := congrArg Mr (hInv p)
  have hH (p : Point n) : H (T p) = Hr p := congrArg Hr (hInv p)
  refine ⟨U, M, H, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hDifferentiable := (hzH.contDiffAt (hOpen.mem_nhds (hmapHalf hp))).differentiableAt
      (by norm_num)
    rw [hU, hM, hH]
    apply (has_cone_angular_blocks_spineRescale_iff A hs₂ y₀ hρ.ne'
      hDifferentiable (Ur p) (Mr p) (Hr p)).mp
    have hBlock := hBlocks p hp
    change has_cone_angular_blocks A hs₂ zHr qr p (Ur p) (Mr p) (Hr p) at hBlock
    rw [hqr] at hBlock
    exact hBlock
  · have hgradH : EqOn (fun p => WithLp.toLp 2 (cylGradient zHr p, Ur p))
        ((fun p => WithLp.toLp 2 (cylGradient zH p, U p)) ∘ T) (cylinder n (1 / 2)) := by
      intro p hp
      have hDiff := (hzH.contDiffAt (hOpen.mem_nhds (hmapHalf hp))).differentiableAt
        (by norm_num)
      change WithLp.toLp 2 (cylGradient zHr p, Ur p) =
        WithLp.toLp 2 (cylGradient zH (T p), U (T p))
      rw [cylGradient_spineRescale y₀ hρ.ne' hDiff, hU]
    have hhessH : EqOn (fun p => WithLp.toLp 2
        (weightedHessian zHr p, WithLp.toLp 2 (Mr p, WithLp.toLp 2 (Mr p, Hr p))))
        ((fun p => WithLp.toLp 2
          (weightedHessian zH p, WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))) ∘ T)
        (cylinder n (1 / 2)) := by
      intro p hp
      have hDiff := hzH.contDiffAt (hOpen.mem_nhds (hmapHalf hp))
      change WithLp.toLp 2
        (weightedHessian zHr p, WithLp.toLp 2 (Mr p, WithLp.toLp 2 (Mr p, Hr p))) =
        WithLp.toLp 2
          (weightedHessian zH (T p), WithLp.toLp 2 (M (T p), WithLp.toLp 2 (M (T p), H (T p))))
      rw [weightedHessian_spineRescale y₀ hρ.ne' hDiff, hM, hH]
    have hgrad0 : EqOn (cylGradient z0r) (cylGradient z0 ∘ T) (cylinder n (1 / 2)) :=
      fun _ hp => cylGradient_spineRescale y₀ hρ.ne'
        ((hz0.contDiffAt (hOpen.mem_nhds (hmapHalf hp))).differentiableAt (by norm_num))
    have hhess0 : EqOn (weightedHessian z0r) (weightedHessian z0 ∘ T) (cylinder n (1 / 2)) :=
      fun _ hp => weightedHessian_spineRescale y₀ hρ.ne' (hz0.contDiffAt (hOpen.mem_nhds (hmapHalf hp)))
    have hgrad1 : EqOn (rCylGradient z1r) (rCylGradient z1 ∘ T) (cylinder n (1 / 2)) :=
      fun _ hp => rCylGradient_spineRescale y₀ hρ.ne'
        ((hz1.contDiffAt (hOpen.mem_nhds (hmapHalf hp))).differentiableAt (by norm_num))
    have hhess1 : EqOn (rSqCylHessian z1r) (rSqCylHessian z1 ∘ T) (cylinder n (1 / 2)) :=
      fun _ hp => rSqCylHessian_spineRescale y₀ hρ.ne' (hz1.contDiffAt (hOpen.mem_nhds (hmapHalf hp)))
    have hAnchorEq : cylSup 1 zHr + cylSup 1 z0r + cylSup 1 (fun p : Point n => p.1 • z1r p) =
        ENNReal.ofReal (ρ⁻¹) * anchor := anchor_spineRescale y₀ hρ zH z0 z1
    have hqEqOn : EqOn qr (q ∘ T) (cylinder n (1 / 2)) := fun p _ => congrFun hqr p
    have hz1EqOn : EqOn z1r (z1 ∘ T) (cylinder n (1 / 2)) := fun _ _ => rfl
    dsimp only
    rw [cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hqEqOn,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hgradH,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hhessH,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hgrad0,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hhess0,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hz1EqOn,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hgrad1,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hhess1, ← hYeq, ← hAnchorEq]
    exact hEstimate

end Schauder.Analyticity
