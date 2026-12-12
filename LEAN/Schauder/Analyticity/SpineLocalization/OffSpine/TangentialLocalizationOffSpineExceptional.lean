import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineFinite
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineLowEstimates
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineSobolev
import Schauder.Estimates.Exceptional.ExceptionalModeEquation
import Schauder.Estimates.Exceptional.ExceptionalModeSumBounds

/-!
# Off-spine Sobolev jets for the finite exceptional modes
-/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped BigOperators ContDiff Laplacian NNReal

open private offSpine_radius_pos from Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineLowEstimates
open private holderBoundOn_piLp_two from Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineSobolev

private theorem holderBoundOn_modeSum {X I E : Type*} [PseudoMetricSpace X]
    [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set X} {α K B : ℝ≥0} (w : I → E) (u : I → X → ℝ)
    (hu : ∀ i, HolderBoundOn α W (u i) K) (hB : (∑ i, ‖w i‖₊) ≤ B) :
    HolderBoundOn α W (fun x => ∑ i, u i x • w i) (B * K) := by
  classical
  have hOne (i : I) : HolderBoundOn α W (fun x => u i x • w i) (‖w i‖₊ * K) := by
    have hL : ‖scalarToModeCLM (w i)‖₊ ≤ ‖w i‖₊ := by
      exact_mod_cast norm_scalarToModeCLM_le (w i)
    simpa only [scalarToModeCLM_apply] using
      ((hu i).clm (scalarToModeCLM (w i))).mono (mul_le_mul_of_nonneg_right hL zero_le)
  have hSum (J : Finset I) : HolderBoundOn α W (fun x => ∑ i ∈ J, u i x • w i)
      (∑ i ∈ J, ‖w i‖₊ * K) := by
    induction J using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨fun _ _ => by simp, HolderWith.zero.holderOnWith W⟩
    | insert i J hi hJ =>
      simpa only [Finset.sum_insert hi] using (hOne i).add hJ
  exact (hSum Finset.univ).mono (by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right hB zero_le)

private theorem fderiv_nested_clm_comp {V E F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {q : V → E} {x : V} (hq : ContDiffAt ℝ 2 q x) (v w : V) :
    fderiv ℝ (fun y => fderiv ℝ (L ∘ q) y w) x v =
      L (fderiv ℝ (fun y => fderiv ℝ q y w) x v) := by
  have hNear : (fun y => fderiv ℝ (L ∘ q) y w) =ᶠ[nhds x]
      L ∘ fun y => fderiv ℝ q y w :=
    (hq.eventually (by norm_num)).mono fun y hy => by
      change fderiv ℝ (L ∘ q) y w = L (fderiv ℝ q y w)
      rw [L.fderiv_comp_left (hy.differentiableAt (by norm_num)), ContinuousLinearMap.comp_apply]
  have hInner : DifferentiableAt ℝ (fun y => fderiv ℝ q y w) x :=
    ((hq.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [hNear.fderiv_eq, L.fderiv_comp_left hInner, ContinuousLinearMap.comp_apply]

/-- On an off-spine ball, the finite exceptional expansion gives the same
higher Sobolev jets as the original normalized height, with a bound uniform
over the allowed eigenvalues and mode-synthesis norms. The radial derivatives
in the conclusion are measured in the physical coordinates before the
ball is rescaled. -/
theorem exists_offSpine_exceptional_basis_weighted_estimate
    (n k s : ℕ) (hs₂ : 2 ≤ s) (φ : ContDiffBump (0 : SpineBase n))
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (cMax B : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
      (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {I : Type*} [Fintype I]
      (U : I → SmoothNormalSection A) (μ : I → ℝ),
      (∀ i, satisfies_link_eigen_equation A (μ i) (U i)) →
      (∀ i, ‖((k : ℝ) - 1 - μ i)‖₊ ≤ cMax) →
      let b (i : I) := (smoothLinkSobolev A hsphere 0 (U i)).val
      let w (t : ℕ) (i : I) := smoothLinkSobolev A hsphere t (U i)
      Orthonormal ℝ b →
      (∀ t, t = s ∨ t = s + 1 ∨ t = s + 2 → (∑ i, ‖w t i‖₊) ≤ B) →
      ∀ (p : SpineBase n) {ρ : ℝ}, 0 < ρ →
        ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ {q f : Point n → LinkSobolev A s} {M G : ℝ≥0},
        let P := spineBaseChart n
        let e := spineBaseBasis n
        let T := fun x : SpineBase n => p + ρ • x
        let X := fun x : SpineBase n => P (T x)
        let O := P '' ball p (ρ * (1 / 8))
        let S := ball (0 : SpineBase n) (1 / 8)
        let W := ball (0 : SpineBase n) (1 / 16)
        let r := superlinearRadius (spineBaseRadial n)
        let ratio : ℝ≥0 := (ρ / r p).toNNReal
        let qH := q ∘ P
        ContDiffOn ℝ 2 q O →
        (∀ y ∈ O, ‖q y‖ ≤ M) →
        HolderBoundOn α S (fun x => f (X x)) G →
        (∀ y ∈ O, lowerLinkJet A (Nat.zero_le s) (q y) ∈ Submodule.span ℝ (range b)) →
        (∀ y ∈ O, has_shifted_jacobi_value A k hs₂ (q y)
          (normalizedSuperlinearBase k q y - f y)) →
        let N : ℝ≥0 := Fintype.card (Unit ⊕ Fin n)
        let K : ℝ≥0 := B * (C * (G + (ratio ^ 2)⁻¹ * M))
        ∃ (Q : SpineBase n → LinkSobolev A (s + 2))
          (G₁ : SpineBase n → PiLp 2 (fun _ : Unit ⊕ Fin n => LinkSobolev A (s + 1))),
          (∀ x ∈ W, lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q x) = q (X x)) ∧
          (∀ x ∈ W, ∀ j, lowerLinkSobolevCLM A (show s ≤ s + 1 by omega) (G₁ x j) =
            r (T x) • fderiv ℝ qH (T x) (e j)) ∧
          HolderBoundOn α W Q K ∧ HolderBoundOn α W G₁ (N * K) ∧
          HolderBoundOn α W (fun x =>
            WithLp.toLp 2 (fun i : Unit ⊕ Fin n =>
              WithLp.toLp 2 (fun j : Unit ⊕ Fin n => r (T x) ^ 2 •
                fderiv ℝ (fun y => fderiv ℝ qH y (e j)) (T x) (e i)))) (N * (N * K)) := by
  classical
  let e₀ := spineBaseBasis n
  let i₀ : Unit ⊕ Fin n := .inl ()
  obtain ⟨C, hC⟩ :=
    exists_offSpine_finiteBlock_weighted_interior_estimate φ k cMax hα₀ hα₁ e₀ i₀
  refine ⟨C, ?_⟩
  intro l d Γ A hsphere I _ U μ hEig hcMax b w hb hB
    p ρ hρ hρp q f M G P e T X O S W r ratio qH hq hM hf hmem hEq N K
  let Ω := ball p (ρ * (1 / 8))
  have hPO : MapsTo P Ω O := fun _ hy => mem_image_of_mem P hy
  have hTW : MapsTo T W Ω :=
    (mapsTo_exceptional_rescale_ball p hρ (1 / 8)).mono_left (ball_subset_ball (by norm_num))
  have hO : IsOpen O := P.toHomeomorph.isOpen_image.mpr isOpen_ball
  have hAt (y : SpineBase n) (hy : y ∈ Ω) : ContDiffAt ℝ 2 q (P y) :=
    hq.contDiffAt (hO.mem_nhds (hPO hy))
  have hqH : ContDiffOn ℝ 2 qH Ω := hq.comp P.toContinuousLinearMap.contDiff.contDiffOn hPO
  have hr₀ : 0 < r p := hρ.trans_le hρp
  let L (i : I) := linkModeCoeffCLM A s (b i)
  let a (i : I) := L i ∘ qH
  let K₀ := C * (G + (ratio ^ 2)⁻¹ * M)
  have hbEig (i : I) : b i ∈ linkEigenJets A (μ i) :=
    ⟨U i, hEig i, ae_smoothLinkSobolev A hsphere (U i)⟩
  have hL (i : I) : ‖L i‖ ≤ 1 :=
    (norm_linkModeCoeffCLM_le A s (b i)).trans_eq (hb.norm_eq_one i)
  have hScalar (i : I) :
      HolderBoundOn α W (fun x => a i (T x)) K₀ ∧
      (∀ j, HolderBoundOn α W (fun x => r (T x) • fderiv ℝ (a i) (T x) (e j)) K₀) ∧
      (∀ j j', HolderBoundOn α W (fun x => r (T x) ^ 2 •
        fderiv ℝ (fun y => fderiv ℝ (a i) y (e j')) (T x) (e j)) K₀) := by
    let u := L i ∘ q
    let g (y : SpineBase n) := L i (f (P y))
    have hu : ContDiffOn ℝ 2 (a i) Ω := (L i).contDiff.comp_contDiffOn hqH
    have hMf (y : SpineBase n) (hy : y ∈ Ω) : ‖a i y‖ ≤ (M : ℝ) := by
      calc
        ‖a i y‖ ≤ ‖L i‖ * ‖q (P y)‖ := (L i).le_opNorm (q (P y))
        _ ≤ 1 * ‖q (P y)‖ := mul_le_mul_of_nonneg_right (hL i) (norm_nonneg _)
        _ ≤ M := by rw [one_mul]; exact hM _ (hPO hy)
    have hLnn : ‖L i‖₊ ≤ (1 : ℝ≥0) := by exact_mod_cast hL i
    have hGf : HolderBoundOn α S (fun x => g (T x)) G :=
      (hf.clm (L i)).mono ((mul_le_mul_of_nonneg_right hLnn zero_le).trans_eq (one_mul G))
    have hEqf (y : SpineBase n) (hy : y ∈ Ω) :
        r y ^ 2 • Δ (a i) y + fderiv ℝ (a i) y ((((k : ℝ) + 1) * r y) • spineBaseRadial n) +
          ((k : ℝ) - 1 - μ i) • a i y = g y := by
      have hp : (P y).1 ≠ 0 := by
        exact (show 0 < (P y).1 by
          simpa only [P, superlinearRadius_spineBase] using offSpine_radius_pos hr₀ hρp hy).ne'
      have hGraph : has_shifted_jacobi_value A k hs₂ (q (P y))
          ((P y).1 • translationOp k (fun x => x.1 • q x) (P y) -
            ((k : ℝ) - 1) • q (P y) - f (P y)) := by
        rw [radial_smul_translationOp_sub_eq_normalizedSuperlinearBase k hp (hAt y hy)]
        exact hEq _ (hPO hy)
      have hScalarEq := exceptional_scalar_equation_of_has_shifted_jacobi_value
        A hsphere U b μ (fun _ => rfl) hEig hbEig hb hs₂ hp (hAt y hy)
          (hmem _ (hPO hy)) hGraph (hbEig i)
      have hOnChart := normalizedSuperlinearBase_spineBaseChart k u y
        ((L i).contDiff.contDiffAt.comp (P y) (hAt y hy))
      change r y ^ 2 • Δ (a i) y +
        fderiv ℝ (a i) y ((((k : ℝ) + 1) * r y) • spineBaseRadial n) =
          normalizedSuperlinearBase k u (P y) at hOnChart
      rw [hOnChart, smul_eq_mul]
      simpa only [u, g, a, qH, L, Function.comp_def, linkModeCoeffCLM_apply] using hScalarEq
    have h := hC (c := (k : ℝ) - 1 - μ i) (hcMax i) p hρ hρp hu hMf hGf hEqf
    simpa only [W, T, K₀, ratio, r, e, e₀, i₀, spineBaseRadial,
      Module.finrank_self, Nat.cast_one, one_mul] using h
  have hBnd (t : ℕ) (ht : t = s ∨ t = s + 1 ∨ t = s + 2)
      (u : I → SpineBase n → ℝ) (hu : ∀ i, HolderBoundOn α W (u i) K₀) :
      HolderBoundOn α W (fun x => ∑ i, u i x • w t i) K :=
    holderBoundOn_modeSum (w t) u hu (hB t ht)
  let Q (x : SpineBase n) := ∑ i, a i (T x) • w (s + 2) i
  let G₁ (x : SpineBase n) := WithLp.toLp 2 (fun j =>
    ∑ i, (r (T x) • fderiv ℝ (a i) (T x) (e j)) • w (s + 1) i)
  let G₂ (x : SpineBase n) := WithLp.toLp 2 (fun j =>
    WithLp.toLp 2 (fun j' => ∑ i, (r (T x) ^ 2 •
      fderiv ℝ (fun y => fderiv ℝ (a i) y (e j')) (T x) (e j)) • w s i))
  have hQ : HolderBoundOn α W Q K :=
    hBnd (s + 2) (Or.inr (Or.inr rfl)) _ (fun i => (hScalar i).1)
  have hG : HolderBoundOn α W G₁ (N * K) :=
    holderBoundOn_piLp_two fun j => hBnd (s + 1) (Or.inr (Or.inl rfl)) _
      (fun i => (hScalar i).2.1 j)
  have hH : HolderBoundOn α W G₂ (N * (N * K)) :=
    holderBoundOn_piLp_two fun j => holderBoundOn_piLp_two fun j' =>
      hBnd s (Or.inl rfl) _ (fun i => (hScalar i).2.2 j j')
  let F : LinkSobolev A s →L[ℝ] LinkSobolev A s :=
    ∑ i, (scalarToModeCLM (w s i)).comp (L i)
  have hF (z : LinkSobolev A s) : F z = ∑ i, L i z • w s i := by
    simp only [F, sum_apply, ContinuousLinearMap.comp_apply, scalarToModeCLM_apply]
  have hRep (y : SpineBase n) (hy : y ∈ Ω) : qH y = ∑ i, a i y • w s i := by
    simpa only [qH, a, L, w, Function.comp_apply, linkModeCoeffCLM_apply] using
      eq_sum_linkModeCoeff_smul_smoothLinkSobolev A hsphere U b (fun _ => rfl) hb
        (q (P y)) (hmem _ (hPO hy))
  have hFixed (y : SpineBase n) (hy : y ∈ Ω) : (F ∘ qH) y = qH y := by
    simpa only [Function.comp_apply, hF, a] using (hRep y hy).symm
  have hFixed₁ (y : SpineBase n) (hy : y ∈ Ω) (v : SpineBase n) :
      fderiv ℝ (F ∘ qH) y v = fderiv ℝ qH y v := by
    have hNear : F ∘ qH =ᶠ[nhds y] qH := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hFixed z hz
    exact congrArg (fun D : SpineBase n →L[ℝ] LinkSobolev A s => D v) hNear.fderiv_eq
  have hEqRow₁ (y : SpineBase n) (hy : y ∈ Ω) (v : SpineBase n) :
      fderiv ℝ qH y v = ∑ i, fderiv ℝ (a i) y v • w s i := by
    have hDiff := ((hqH.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num))
    rw [← hFixed₁ y hy v, F.fderiv_comp_left hDiff, ContinuousLinearMap.comp_apply, hF]
    have hProj (i : I) : fderiv ℝ (a i) y v = L i (fderiv ℝ qH y v) := by
      dsimp only [a]
      rw [(L i).fderiv_comp_left hDiff, ContinuousLinearMap.comp_apply]
    simp only [hProj]
  have hEqRow₂ (y : SpineBase n) (hy : y ∈ Ω) (v w' : SpineBase n) :
      fderiv ℝ (fun z => fderiv ℝ qH z w') y v =
        ∑ i, fderiv ℝ (fun z => fderiv ℝ (a i) z w') y v • w s i := by
    have hDiff := hqH.contDiffAt (isOpen_ball.mem_nhds hy)
    have hNear : (fun z => fderiv ℝ (F ∘ qH) z w') =ᶠ[nhds y]
        fun z => fderiv ℝ qH z w' := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact hFixed₁ z hz w'
    rw [← hNear.fderiv_eq, fderiv_nested_clm_comp F hDiff, hF]
    have hProj (i : I) : fderiv ℝ (fun z => fderiv ℝ (a i) z w') y v =
        L i (fderiv ℝ (fun z => fderiv ℝ qH z w') y v) :=
      fderiv_nested_clm_comp (L i) hDiff v w'
    simp only [hProj]
  refine ⟨Q, G₁, ?_, ?_, hQ, hG, ?_⟩
  · intro x hx
    change lowerLinkSobolevCLM A (show s ≤ s + 2 by omega)
      (∑ i, a i (T x) • w (s + 2) i) = qH (T x)
    rw [hRep (T x) (hTW hx)]
    simp only [map_sum, map_smul, w, lowerLinkSobolevCLM_smoothLinkSobolev]
  · intro x hx j
    change lowerLinkSobolevCLM A (show s ≤ s + 1 by omega)
      (∑ i, (r (T x) • fderiv ℝ (a i) (T x) (e j)) • w (s + 1) i) = _
    rw [hEqRow₁ (T x) (hTW hx)]
    simp only [map_sum, map_smul, w, lowerLinkSobolevCLM_smoothLinkSobolev, Finset.smul_sum,
      smul_smul, smul_eq_mul]
  · refine hH.congr fun x hx => ?_
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro j'
    change (∑ i, (r (T x) ^ 2 • fderiv ℝ
      (fun y => fderiv ℝ (a i) y (e j')) (T x) (e j)) • w s i) =
      r (T x) ^ 2 • fderiv ℝ (fun y => fderiv ℝ qH y (e j')) (T x) (e j)
    rw [hEqRow₂ (T x) (hTW hx)]
    simp only [Finset.smul_sum, smul_smul, smul_eq_mul]

end Schauder.Analyticity
