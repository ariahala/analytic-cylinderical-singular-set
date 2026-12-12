import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineExceptional
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineExceptionalBasis
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineGeometricHigh

/-! The geometric high-mode estimate on an off-spine ball. -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff NNReal

open private minimalFixed_norm_eq_one complement_rCylGradient_apply
  from Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedHighEstimate
open private spineBasisIndex offSpine_chart_first offSpine_chart_second
  from Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineLowEstimates
open private offSpineBasisIndex holderBoundOn_map_linearIsometry
  from Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineGeometricHigh
open private piLpTwoMapIsometry
  from Schauder.Estimates.Superlinear.Spectral.SuperlinearLinkHighToAmbient
open private rCylGradient_component rSqCylHessian_component
  from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

noncomputable section

private theorem offSpine_projected_graph {l d n s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {I : Type*} [Fintype I]
    (k : ℕ) (U : I → SmoothNormalSection A) (μ : I → ℝ)
    (hU : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    (hs₂ : 2 ≤ s) {q f : Point n → LinkSobolev A s}
    {y : Point n} (hq : ContDiffAt ℝ 2 q y) {u : LinkSobolev A (s + 2)}
    (hu : agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q y))
    (hJ : has_shifted_jacobi_image A k s u (normalizedSuperlinearBase k q y - f y)) :
    let P := finiteLinkModeProjection A hsphere U s
    let L := ContinuousLinearMap.id ℝ (LinkSobolev A s) - P
    has_shifted_jacobi_value A k hs₂ ((P ∘ q) y)
      (normalizedSuperlinearBase k (P ∘ q) y - (P ∘ f) y) ∧
    ∃ w : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) w ((L ∘ q) y) ∧
      has_shifted_jacobi_image A k s w
        (normalizedSuperlinearBase k (L ∘ q) y - (L ∘ f) y) := by
  intro P L
  let D := lowerLinkSobolevCLM A (show s ≤ s + 2 by omega)
  let Pu := finiteLinkModeProjection A hsphere U (s + 2) u
  let v := normalizedSuperlinearBase k q y - f y
  have hD : D u = q y := (agrees_at_lower_order_iff A _ _ _).1 hu
  have hDe : D Pu = (P ∘ q) y := by
    rw [show D Pu = P (D u) from lowerLinkSobolevCLM_finiteLinkModeProjection A hsphere U _ u]
    simp only [hD, Function.comp_apply]
  have hImage (T : LinkSobolev A s →L[ℝ] LinkSobolev A s) :
      T v = normalizedSuperlinearBase k (T ∘ q) y - (T ∘ f) y := by
    rw [normalizedSuperlinearBase_comp_clm T k hq]
    exact map_sub T _ _
  have hEx : has_shifted_jacobi_image A k s Pu (P v) :=
    finiteLinkModeProjection_has_shiftedJacobi_value A hsphere k U μ hU
      (show 2 ≤ s + 2 by omega) hJ
  have hSu : has_shifted_jacobi_image A k s (u - Pu) (L v) :=
    has_jacobi_value_sub A ((k : ℝ) - 1) (show 2 ≤ s + 2 by omega) hJ hEx
  refine ⟨?_, u - Pu, ?_, by rw [← hImage L]; exact hSu⟩
  · have hLow := (has_jacobi_value_lower_input A ((k : ℝ) - 1)
      (show s ≤ s + 2 by omega) hs₂ Pu (P v)).2 hEx
    change has_shifted_jacobi_value A k hs₂ (D Pu) (P v) at hLow
    rwa [hDe, hImage P] at hLow
  · apply (agrees_at_lower_order_iff A _ _ _).2
    change D (u - Pu) = q y - P (q y)
    simp only [map_sub, hD, hDe, Function.comp_apply]

private def offSpineReindex {n : ℕ} (E : Type*) [NormedAddCommGroup E] [Module ℝ E] :
    PiLp 2 (fun _ : Unit ⊕ Fin n => E) ≃ₗᵢ[ℝ] PiLp 2 (fun _ : Fin (n + 1) => E) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ E (offSpineBasisIndex n).symm

private theorem offSpineReindex_apply {n : ℕ} {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (v : PiLp 2 (fun _ : Unit ⊕ Fin n => E)) (i : Fin (n + 1)) :
    offSpineReindex E v i = v (spineBasisIndex n i) := rfl

set_option maxHeartbeats 950000 in
/-- Uniform off-spine estimates for the higher Sobolev jets of the full
geometric high block, including both the superlinear and exceptional modes. -/
theorem exists_offSpine_geometric_high_jet_estimate
    (l m n s : ℕ) (hl : 1 ≤ l) (hs₂ : 2 ≤ s) (Γ : Set (Vec (l + 1 + m)))
    (φ : ContDiffBump (0 : SpineBase n)) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let k := l + 1
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas l Γ), is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A k αsp → (α : ℝ) < αsp →
      ∀ (p : SpineBase n) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ {q f : Point n → LinkSobolev A s} {M G : ℝ≥0},
        let chart := spineBaseChart n
        let T := fun x : SpineBase n => p + ρ • x
        let X := fun x => chart (T x)
        let O := chart '' ball p (ρ * (1 / 8))
        let S := ball (0 : SpineBase n) (1 / 8)
        let W := ball (0 : SpineBase n) (1 / 16)
        let ratio : ℝ≥0 := (ρ / superlinearRadius (spineBaseRadial n) p).toNNReal
        (∀ y ∈ O, is_high_link_section A k (q y)) →
        ContDiffOn ℝ 2 q O →
        (∀ y ∈ O, ‖q y‖ ≤ M) →
        HolderBoundOn α S (fun x => f (X x)) G →
        (∀ y ∈ O, ∃ u : LinkSobolev A (s + 2),
          agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q y) ∧
          has_shifted_jacobi_image A k s u (normalizedSuperlinearBase k q y - f y)) →
        let N : ℝ≥0 := ↑(n + 1 : ℕ)
        let K : ℝ≥0 := C * (G + (ratio ^ 2)⁻¹ * M)
        ∃ (Q : SpineBase n → LinkSobolev A (s + 2))
          (F : SpineBase n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ x ∈ W, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q x) (q (X x))) ∧
          (∀ x ∈ W, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
            (F x) (rCylGradient q (X x))) ∧
          HolderBoundOn α W Q K ∧ HolderBoundOn α W F (N * K) ∧
          HolderBoundOn α W (fun x => rSqCylHessian q (X x)) (N * (N * K)) := by
  classical
  intro k
  obtain ⟨j, μ, cMax, B, D, hμ, hcMax, hBasis⟩ :=
    exists_uniform_offSpine_exceptional_basis l m s hl Γ
  obtain ⟨Cp, hp⟩ := exists_superlinear_offSpine_geometric_jet_estimate l m n s Γ φ hα₀ hα₁
  obtain ⟨Ce, he⟩ := exists_offSpine_exceptional_basis_weighted_estimate n k s hs₂ φ hα₀ hα₁ cMax B
  refine ⟨(Cp + B * Ce) * D, ?_⟩
  intro A hA αsp hsp hαsp p ρ hρ hρp q f M G chart T X O S W ratio hHigh hq hM hf hGraph N K
  let hsphere := minimalFixed_norm_eq_one A hA
  obtain ⟨U, hEig, hb, hRange, hB, hPD, hLD⟩ := hBasis A hA
  let P := finiteLinkModeProjection A hsphere U s
  let L := ContinuousLinearMap.id ℝ (LinkSobolev A s) - P
  have hO : IsOpen O := chart.toHomeomorph.isOpen_image.mpr isOpen_ball
  have hX : MapsTo X W O := fun _ hx => mem_image_of_mem chart
    (mapsTo_exceptional_rescale_ball p hρ (1 / 8) (ball_subset_ball (by norm_num) hx))
  have hAt (x : SpineBase n) (hx : x ∈ W) : ContDiffAt ℝ 2 q (X x) :=
    hq.contDiffAt (hO.mem_nhds (hX hx))
  have hSplit (y : Point n) (hy : y ∈ O) :
      lowerLinkJet A (Nat.zero_le s) ((P ∘ q) y) ∈ exceptionalLinkRange A k ∧
      is_superlinear_section A k ((L ∘ q) y) :=
    finiteLinkModeProjection_splits_high A hsphere k U μ hμ hEig hb hRange (q y) (hHigh y hy)
  have heMem (y : Point n) (hy : y ∈ O) :
      lowerLinkJet A (Nat.zero_le s) ((P ∘ q) y) ∈
        Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) := by
    change lowerLinkJet A (Nat.zero_le s) ((P ∘ q) y) ∈
      (Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) :
        Set (LinkJetL2 A 0))
    rw [hRange]
    exact (hSplit y hy).1
  have hDiff (V : LinkSobolev A s →L[ℝ] LinkSobolev A s) :
      ContDiffOn ℝ 2 (V ∘ q) O := V.contDiff.comp_contDiffOn hq
  have hBound (V : LinkSobolev A s →L[ℝ] LinkSobolev A s) (hV : ‖V‖ ≤ (D : ℝ)) :
      ∀ y ∈ O, ‖(V ∘ q) y‖ ≤ (↑(D * M) : ℝ) := by
    intro y hy
    rw [Function.comp_apply, NNReal.coe_mul]
    exact (V.le_of_opNorm_le hV _).trans (mul_le_mul_of_nonneg_left (hM y hy) D.coe_nonneg)
  have hF (V : LinkSobolev A s →L[ℝ] LinkSobolev A s) (hV : ‖V‖ ≤ (D : ℝ)) :
      HolderBoundOn α S (fun x => (V ∘ f) (X x)) (D * G) := by
    have hV' : ‖V‖₊ ≤ D := by exact_mod_cast hV
    exact (hf.clm V).mono (mul_le_mul_of_nonneg_right hV' zero_le)
  have hGraphSplit (y : Point n) (hy : y ∈ O) :
      has_shifted_jacobi_value A k hs₂ ((P ∘ q) y)
        (normalizedSuperlinearBase k (P ∘ q) y - (P ∘ f) y) ∧
      ∃ u : LinkSobolev A (s + 2),
        agrees_at_lower_order A (show s ≤ s + 2 by omega) u ((L ∘ q) y) ∧
        has_shifted_jacobi_image A k s u
          (normalizedSuperlinearBase k (L ∘ q) y - (L ∘ f) y) := by
    obtain ⟨u, hu, hJ⟩ := hGraph y hy
    exact offSpine_projected_graph A hsphere k U μ hEig hs₂ (hq.contDiffAt (hO.mem_nhds hy)) hu hJ
  obtain ⟨Qp, Fp, hQp, hFp, hQpB, hFpB, hHpB⟩ := hp A hA αsp hsp hαsp p hρ hρp
    (q := L ∘ q) (f := L ∘ f) (M := D * M) (G := D * G) (fun y hy => (hSplit y hy).2)
    (hDiff L) (hBound L hLD) (hF L hLD) (fun y hy => (hGraphSplit y hy).2)
  obtain ⟨Qe, Fe, hQe, hFe, hQeB, hFeB, hHeB⟩ := he A hsphere U μ hEig hcMax hb hB p hρ hρp
    (q := P ∘ q) (f := P ∘ f) (M := D * M) (G := D * G) (hDiff P) (hBound P hPD)
    (hF P hPD) heMem (fun y hy => (hGraphSplit y hy).1)
  let r := superlinearRadius (spineBaseRadial n)
  let H₀ (x : SpineBase n) := WithLp.toLp 2 (fun i : Unit ⊕ Fin n =>
    WithLp.toLp 2 (fun j : Unit ⊕ Fin n => r (T x) ^ 2 •
      fderiv ℝ (fun y => fderiv ℝ ((P ∘ q) ∘ chart) y (spineBaseBasis n j))
        (T x) (spineBaseBasis n i)))
  let J₀ := (offSpineReindex (n := n) (LinkSobolev A s)).toLinearIsometry
  let J₁ := (offSpineReindex (n := n) (LinkSobolev A (s + 1))).toLinearIsometry
  let JH := (piLpTwoMapIsometry (ι := Fin (n + 1)) J₀).comp
    ((offSpineReindex (n := n) (PiLp 2 (fun _ : Unit ⊕ Fin n => LinkSobolev A s))).toLinearIsometry)
  let Fe' := J₁ ∘ Fe
  have hHF : EqOn (JH ∘ H₀) (fun x => rSqCylHessian (P ∘ q) (X x)) W := by
    intro x hx
    apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j'
    rw [rSqCylHessian_component]
    change r (T x) ^ 2 •
      fderiv ℝ (fun y => fderiv ℝ ((P ∘ q) ∘ chart) y (spineBaseBasis n (spineBasisIndex n j')))
        (T x) (spineBaseBasis n (spineBasisIndex n i)) = _
    rw [offSpine_chart_second (x := T x) (P.contDiff.contDiffAt.comp (X x) (hAt x hx)) i j']
    simp only [r, superlinearRadius_spineBase, X, chart]
  have hFE := holderBoundOn_map_linearIsometry hFeB J₁
  have hHE := (holderBoundOn_map_linearIsometry hHeB JH).congr hHF
  have hN : (↑(Fintype.card (Unit ⊕ Fin n)) : ℝ≥0) = N := by
    simp only [N, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, add_comm]
  rw [hN] at hFE hHE
  let R : ℝ≥0 := D * G + (ratio ^ 2)⁻¹ * (D * M)
  have hK : Cp * R + B * (Ce * R) = K := by
    dsimp only [R, K]
    ring
  refine ⟨fun x => Qp x + Qe x, fun x => Fp x + Fe' x, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    apply (agrees_at_lower_order_iff A _ _ _).2
    rw [map_add, (agrees_at_lower_order_iff A _ _ _).1 (hQp x hx), hQe x hx]
    exact sub_add_cancel _ _
  · intro x hx i
    apply (agrees_at_lower_order_iff A _ _ _).2
    rw [PiLp.add_apply, map_add, (agrees_at_lower_order_iff A _ _ _).1 (hFp x hx i)]
    have hFeCoord : lowerLinkSobolevCLM A (show s ≤ s + 1 by omega) (Fe' x i) =
        rCylGradient (P ∘ q) (X x) i := by
      change lowerLinkSobolevCLM A _ (Fe x (spineBasisIndex n i)) = _
      rw [hFe x hx, rCylGradient_component,
        offSpine_chart_first (x := T x)
          ((P.contDiff.contDiffAt.comp (X x) (hAt x hx)).differentiableAt (by norm_num)) i,
        superlinearRadius_spineBase]
    rw [hFeCoord]
    exact complement_rCylGradient_apply ((hAt x hx).differentiableAt (by norm_num)) P i
  · have h := hQpB.add hQeB
    change HolderBoundOn α W _ (Cp * R + B * (Ce * R)) at h
    rwa [hK] at h
  · have h := hFpB.add hFE
    change HolderBoundOn α W _ (N * (Cp * R) + N * (B * (Ce * R))) at h
    rwa [← mul_add, hK] at h
  · have hH := (hHpB.add hHE).congr
      (fun x hx => rSqCylHessian_complementary_clm P (hAt x hx))
    change HolderBoundOn α W _ (N * (N * (Cp * R)) + N * (N * (B * (Ce * R)))) at hH
    rwa [← mul_add, ← mul_add, hK] at hH

end

end Schauder.Analyticity
