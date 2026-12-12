import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineSobolev
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineLowEstimates
import Schauder.Proposition44GeometricProof

/-! The geometric superlinear block on an off-spine chart ball. -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Laplacian NNReal

open private spectral_weighted_shifted_jacobi_image_iff from Schauder.Proposition44GeometricProof
open private piLpTwoMapIsometry contDiffOn_comp_clm
  from Schauder.Estimates.Superlinear.Spectral.SuperlinearLinkHighToAmbient
open private spineBasisIndex spineBaseChart_basis_coordDir
  from Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineLowEstimates
open private rCylGradient_component rSqCylHessian_component
  from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

noncomputable section

private def offSpineBasisIndex (n : ℕ) : Fin (n + 1) ≃ Unit ⊕ Fin n where
  toFun := spineBasisIndex n
  invFun := Sum.elim (fun _ => 0) Fin.succ
  left_inv := Fin.cases rfl (fun _ => rfl)
  right_inv := by
    intro a
    cases a with
    | inl u => cases u; rfl
    | inr i => rfl

private theorem holderBoundOn_map_linearIsometry {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [Module ℝ F]
    {α K : ℝ≥0} {W : Set X} {u : X → E} (hu : HolderBoundOn α W u K)
    (L : E →ₗᵢ[ℝ] F) : HolderBoundOn α W (L ∘ u) K := by
  refine ⟨fun x hx => by simpa only [Function.comp_apply, L.norm_map] using hu.norm_le x hx, ?_⟩
  intro x hx y hy
  change edist (L (u x)) (L (u y)) ≤ _
  rw [L.isometry.edist_eq]
  exact hu.holder x hx y hy

private theorem norm_clm_apply_le_of_opNorm_le_one {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (u : E) : ‖L u‖ ≤ ‖u‖ := by
  simpa only [one_mul] using L.le_of_opNorm_le hL u

private theorem holderBoundOn_clm_contraction {X E F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α K : ℝ≥0} {W : Set X} {u : X → E} (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1)
    (hu : HolderBoundOn α W u K) : HolderBoundOn α W (fun x => L (u x)) K := by
  have hL' : ‖L‖₊ ≤ (1 : ℝ≥0) := by exact_mod_cast hL
  exact (hu.clm L).mono (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL' (show 0 ≤ K from zero_le))

private theorem offSpine_chart_first_normed {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Point n → E} {x : SpineBase n}
    (hz : DifferentiableAt ℝ z (spineBaseChart n x)) (i : Fin (n + 1)) :
    fderiv ℝ (z ∘ spineBaseChart n) x (spineBaseBasis n (spineBasisIndex n i)) =
      dirDeriv (coordDir n i) z (spineBaseChart n x) := by
  let A := (spineBaseChart n).toContinuousLinearMap
  have h : fderiv ℝ (z ∘ A) x = (fderiv ℝ z (A x)).comp A :=
    (hz.hasFDerivAt.comp x A.hasFDerivAt).fderiv
  change fderiv ℝ (z ∘ A) x _ = _
  rw [h, ContinuousLinearMap.comp_apply]
  change dirDeriv (spineBaseChart n (spineBaseBasis n (spineBasisIndex n i))) z (A x) = _
  rw [spineBaseChart_basis_coordDir]
  rfl

private theorem offSpine_chart_second_normed {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Point n → E} {x : SpineBase n}
    (hz : ContDiffAt ℝ 2 z (spineBaseChart n x)) (i j : Fin (n + 1)) :
    fderiv ℝ
      (fun y => fderiv ℝ (z ∘ spineBaseChart n) y (spineBaseBasis n (spineBasisIndex n j))) x
      (spineBaseBasis n (spineBasisIndex n i)) =
        dirDeriv (coordDir n i) (dirDeriv (coordDir n j) z) (spineBaseChart n x) := by
  let A := (spineBaseChart n).toContinuousLinearMap
  let q := z ∘ A
  let v := spineBaseBasis n (spineBasisIndex n i)
  let w := spineBaseBasis n (spineBasisIndex n j)
  have hq : ContDiffAt ℝ 2 q x := hz.comp x A.contDiff.contDiffAt
  have hqD := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let L := ContinuousLinearMap.apply ℝ E w
  have hEval : fderiv ℝ (fun y => fderiv ℝ q y w) x v =
      fderiv ℝ (fderiv ℝ q) x v w := by
    have h := L.hasFDerivAt.comp x hqD.hasFDerivAt
    exact congrArg (fun M : SpineBase n →L[ℝ] E => M v) h.fderiv
  have h := hEval.trans
    ((fderiv_fderiv_comp_clm_apply_of_contDiffAt A z x v w hz).trans
      (dirDeriv_dirDeriv_eq_secondFDeriv hz (A v) (A w)).symm)
  simpa only [q, v, w, A, ContinuousLinearEquiv.coe_coe, spineBaseChart_basis_coordDir] using h

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The off-spine estimate on the superlinear component of the geometric high
block, with the original Sobolev lifts and weights. The gap bound only uses the
Hölder exponent and the link dimension, so the estimate constant precedes the atlas. -/
theorem exists_superlinear_offSpine_geometric_jet_estimate (l m n s : ℕ)
    (Γ : Set (Vec (l + 1 + m))) (φ : ContDiffBump (0 : SpineBase n))
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) :
    let k := l + 1
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas l Γ), is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A k αsp → (α : ℝ) < αsp →
      ∀ (p : SpineBase n) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ {q f : Point n → LinkSobolev A s} {M G : ℝ≥0},
        let chart := spineBaseChart n
        let T := fun x : SpineBase n => p + ρ • x
        let U := chart '' ball p (ρ * (1 / 8))
        let S := ball (0 : SpineBase n) (1 / 8)
        let W := ball (0 : SpineBase n) (1 / 16)
        let ratio : ℝ≥0 := (ρ / superlinearRadius (spineBaseRadial n) p).toNNReal
        (∀ y ∈ U, is_superlinear_section A k (q y)) →
        ContDiffOn ℝ 2 q U →
        (∀ y ∈ U, ‖q y‖ ≤ M) →
        HolderBoundOn α S (fun x => f (chart (T x))) G →
        (∀ y ∈ U, ∃ u : LinkSobolev A (s + 2),
          agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q y) ∧
          has_shifted_jacobi_image A k s u (normalizedSuperlinearBase k q y - f y)) →
        let K : ℝ≥0 := C * (G + (ratio ^ 2)⁻¹ * M)
        ∃ (Q : SpineBase n → LinkSobolev A (s + 2))
          (F : SpineBase n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ x ∈ W, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q x) (q (chart (T x)))) ∧
          (∀ x ∈ W, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
            (F x) (rCylGradient q (chart (T x)))) ∧
          HolderBoundOn α W Q K ∧ HolderBoundOn α W F ((↑(n + 1 : ℕ) : ℝ≥0) * K) ∧
          HolderBoundOn α W (fun x => rSqCylHessian q (chart (T x)))
            ((↑(n + 1 : ℕ) : ℝ≥0) * ((↑(n + 1 : ℕ) : ℝ≥0) * K)) := by
  classical
  intro k
  by_cases hModel : ∃ A : LinkAtlas l Γ, is_minimal_cone_link A
  · obtain ⟨A₀, hA₀⟩ := hModel
    have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using hA₀.1.2.1 θ.property
    have hk : 1 ≤ k := by omega
    have hα : (0 : ℝ) < α := by exact_mod_cast hα₀
    let gap := (α : ℝ) * ((α : ℝ) + (k : ℝ))
    have hgap : 0 < gap := mul_pos hα (add_pos_of_pos_of_nonneg hα (Nat.cast_nonneg k))
    obtain ⟨Bnd, Inv, hBnd, hInv, hscale⟩ := exists_uniform_linkHighSobolev_spectral_scale (l := l) hsphere
    let B : ℝ≥0 := ⟨Bnd s, hBnd s⟩
    let Z := 1 + (k : ℝ) / gap
    have hZ : 0 ≤ Z := add_nonneg zero_le_one (div_nonneg (Nat.cast_nonneg _) hgap.le)
    let D : ℝ≥0 := ⟨Inv s + Inv (s + 1) * Real.sqrt Z + Inv (s + 2) * Z,
      add_nonneg (add_nonneg (hInv s) (mul_nonneg (hInv _) (Real.sqrt_nonneg _)))
        (mul_nonneg (hInv _) hZ)⟩
    let e := (spineBaseBasis n).reindex (offSpineBasisIndex n).symm
    have he (i : Fin (n + 1)) : e i = spineBaseBasis n (spineBasisIndex n i) := by
      simpa only [e, Equiv.symm_symm, offSpineBasisIndex, Equiv.coe_fn_mk] using
        (spineBaseBasis n).reindex_apply (offSpineBasisIndex n).symm i
    have hev : e 0 = spineBaseRadial n := he 0
    obtain ⟨C, hC⟩ := exists_offSpine_sobolev_weighted_interior_estimate φ k hα₀ hα₁ e 0 B D
    refine ⟨C, ?_⟩
    intro A hA αsp hsp hαsp p ρ hρ hρp q f M G chart T U S W ratio hqHigh hq hM hf hGraph K
    obtain ⟨I, b, μ, hb, hE⟩ := hscale A k hk αsp hsp
    choose E hcoef hbnd hinv using hE
    let eigen (i : I) := μ i - ((k : ℝ) - 1)
    have hαgap : gap ≤ αsp * (αsp + (k : ℝ)) :=
      mul_le_mul hαsp.le (add_le_add_left hαsp.le (k : ℝ)) (by positivity)
        (hα.trans hαsp).le
    have hEigen (i : I) : gap ≤ eigen i := by
      refine hαgap.trans ?_
      apply (isLeast_shifted_link_eigenvalue hsp).2
      refine ⟨μ i, (hb i).1, ⟨(b i).val, (hb i).2, ?_⟩, rfl⟩
      intro hi
      have hzero : b i = 0 := Subtype.ext hi
      have hone := b.orthonormal.norm_eq_one i
      rw [hzero, norm_zero] at hone
      exact zero_ne_one hone
    obtain ⟨R₁, R₂, hR₁, hR₂, hRow₁, hRow₂⟩ :=
      exists_linkHighSobolev_graphRowReconstruction A k s b μ hgap hEigen E hcoef hinv
    let H (j : ℕ) := ↥(linkHighSobolevSubspace A k j)
    let normedE : NormedSpace ℝ (LinkSobolev A s) := Submodule.normedSpace (linkSobolevSubspace A s)
    let normedH : NormedSpace ℝ (H s) := instNormedSpaceLinkHighSobolevSubspace A
    let _ : NormedSpace ℝ ↥(linkHighSobolevSubspace A k s) := normedH
    let L₁ := lowerLinkHighSobolevCLM A k (show s ≤ s + 1 by omega)
    let L₂ := lowerLinkHighSobolevCLM A k (show s ≤ s + 2 by omega)
    have hD₀ : ‖(E s).symm.toContinuousLinearMap‖ ≤ (D : ℝ) := by
      apply (hinv s).trans
      change Inv s ≤ Inv s + Inv (s + 1) * Real.sqrt Z + Inv (s + 2) * Z
      linarith only [mul_nonneg (hInv (s + 1)) (Real.sqrt_nonneg Z), mul_nonneg (hInv (s + 2)) hZ]
    have hD₁ (x : lp (fun _ : I => ℝ) 2) : ‖R₁ x‖ ≤ (D : ℝ) * ‖x‖ := by
      apply (hR₁ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
      change Inv (s + 1) * Real.sqrt Z ≤ Inv s + Inv (s + 1) * Real.sqrt Z + Inv (s + 2) * Z
      linarith only [hInv s, mul_nonneg (hInv (s + 2)) hZ]
    have hD₂ (x : lp (fun _ : I => ℝ) 2) : ‖R₂ x‖ ≤ (D : ℝ) * ‖x‖ := by
      apply (hR₂ x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg x))
      change Inv (s + 2) * Z ≤ Inv s + Inv (s + 1) * Real.sqrt Z + Inv (s + 2) * Z
      linarith only [hInv s, mul_nonneg (hInv (s + 1)) (Real.sqrt_nonneg Z)]
    have hHigh := @hC I (H s) (H (s + 1)) (H (s + 2))
      (inferInstanceAs (NormedAddCommGroup (H s))) (instNormedSpaceLinkHighSobolevSubspace A)
      (inferInstanceAs (NormedAddCommGroup (H (s + 1)))) (instNormedSpaceLinkHighSobolevSubspace A)
      (inferInstanceAs (NormedAddCommGroup (H (s + 2)))) (instNormedSpaceLinkHighSobolevSubspace A)
      (Function.Embedding.subtype _) eigen (fun i => hgap.trans_le (hEigen i))
      (E s) L₁ L₂ R₁ R₂ (fun (u : H (s + 2)) (v : H s) =>
        has_shifted_jacobi_image A k s u.val v.val)
      (hbnd s) hD₀ hD₁ hD₂ hRow₁ hRow₂
      (spectral_weighted_shifted_jacobi_image_iff A hsphere hk b μ hb (E s) (hcoef s))
    let P := linkHighSobolevProjection A k s
    let qH := P ∘ q
    let fH := P ∘ f
    let qC := qH ∘ chart
    let fC := fH ∘ chart
    let V := ball p (ρ * (1 / 8))
    have hU : IsOpen U := chart.toHomeomorph.isOpen_image.mpr isOpen_ball
    have hMap : MapsTo chart V U := fun _ hx => mem_image_of_mem chart hx
    have hT : MapsTo T W V :=
      (mapsTo_exceptional_rescale_ball p hρ (1 / 8)).mono_left (ball_subset_ball (by norm_num))
    have hqHd : ContDiffOn ℝ 2 qH U :=
      @contDiffOn_comp_clm n (LinkSobolev A s) (H s) inferInstance normedE inferInstance normedH P U q hq
    have hqCd : ContDiffOn ℝ 2 qC V := hqHd.comp chart.toContinuousLinearMap.contDiff.contDiffOn hMap
    have hqBound (x : SpineBase n) (hx : x ∈ V) : ‖qC x‖ ≤ (M : ℝ) := by
      change ‖P (q (chart x))‖ ≤ _
      exact (@norm_clm_apply_le_of_opNorm_le_one (LinkSobolev A s) (H s) inferInstance normedE
        inferInstance normedH P (norm_linkHighSobolevProjection_le A k s) (q (chart x))).trans
        (hM _ (hMap hx))
    have hfBound : HolderBoundOn α S (fun x => fC (T x)) G :=
      @holderBoundOn_clm_contraction (SpineBase n) (LinkSobolev A s) (H s) inferInstance
        inferInstance normedE inferInstance normedH α G S (fun x => f (chart (T x))) P
        (norm_linkHighSobolevProjection_le A k s) hf
    have hfHigh (y : Point n) (hy : y ∈ U) : is_superlinear_section A k (f y) := by
      obtain ⟨u, hu, hJ⟩ := hGraph y hy
      let Base := normalizedSuperlinearBase k q y
      let Sₕ := linkHighSobolevSubspace A k s
      have hLower : lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) u = q y :=
        (agrees_at_lower_order_iff A _ _ _).1 hu
      have hUp := (is_superlinear_section_lowerLinkSobolevCLM_iff A k (show s ≤ s + 2 by omega) u).1
        (hLower.symm ▸ hqHigh y hy)
      have hIm := ((has_shifted_jacobi_value_iff_high_coefficients A hsphere hk b μ hb
        (show 2 ≤ s + 2 by omega) hUp).1 hJ).1
      have hBase : Base ∈ Sₕ := by
        rw [show Base = (normalizedSuperlinearBase k qH y).val from
          (normalizedSuperlinearBase_linkHighSobolevProjection_val A k hU hqHigh hq hy).symm]
        exact (normalizedSuperlinearBase k qH y).property
      apply (mem_linkHighSobolevSubspace_iff A _).1
      exact sub_sub_cancel Base (f y) ▸ Sₕ.sub_mem hBase ((mem_linkHighSobolevSubspace_iff A _).2 hIm)
    have hEq (x : SpineBase n) (hx : x ∈ V) : ∃ u : H (s + 2), L₂ u = qC x ∧
        has_shifted_jacobi_image A k s u.val
          (superlinearRadius (e 0) x ^ 2 • Δ qC x +
            fderiv ℝ qC x ((((k : ℝ) + 1) * superlinearRadius (e 0) x) • e 0) - fC x).val := by
      have hy := hMap hx
      obtain ⟨u, hu, hJ⟩ := hGraph _ hy
      have hLower : lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) u = q (chart x) :=
        (agrees_at_lower_order_iff A _ _ _).1 hu
      have hUp := (is_superlinear_section_lowerLinkSobolevCLM_iff A k (show s ≤ s + 2 by omega) u).1
        (hLower.symm ▸ hqHigh _ hy)
      let uH : H (s + 2) := ⟨u, (mem_linkHighSobolevSubspace_iff A _).2 hUp⟩
      refine ⟨uH, Subtype.ext ?_, ?_⟩
      · rw [lowerLinkHighSobolevCLM_val]
        exact hLower.trans (linkHighSobolevProjection_val_of_high A (hqHigh _ hy)).symm
      · have hb := normalizedSuperlinearBase_spineBaseChart k qH x
          (hqHd.contDiffAt (hU.mem_nhds hy))
        change superlinearRadius (spineBaseRadial n) x ^ 2 • Δ qC x +
          fderiv ℝ qC x ((((k : ℝ) + 1) * superlinearRadius (spineBaseRadial n) x) • spineBaseRadial n) =
            normalizedSuperlinearBase k qH (chart x) at hb
        have hbVal := normalizedSuperlinearBase_linkHighSobolevProjection_val A k hU hqHigh hq hy
        change (normalizedSuperlinearBase k qH (chart x)).val = normalizedSuperlinearBase k q (chart x) at hbVal
        rw [hev, hb, Submodule.coe_sub, hbVal]
        change has_shifted_jacobi_image A k s u
          (normalizedSuperlinearBase k q (chart x) - (P (f (chart x))).val)
        rw [linkHighSobolevProjection_val_of_high A (hfHigh _ hy)]
        exact hJ
    have hρe : ρ ≤ superlinearRadius (e 0) p := by simpa only [hev] using hρp
    obtain ⟨Q, F, hQ, hF, hQB, hFB, hHB⟩ :=
      hHigh p hρ hρe hqCd hqBound hfBound hEq
    let J₀ := (linkHighSobolevSubspace A k s).subtypeₗᵢ
    let J₁ := (linkHighSobolevSubspace A k (s + 1)).subtypeₗᵢ
    let J₂ := (linkHighSobolevSubspace A k (s + 2)).subtypeₗᵢ
    let JF := piLpTwoMapIsometry (ι := Fin (n + 1)) J₁
    let JH := piLpTwoMapIsometry (ι := Fin (n + 1)) (piLpTwoMapIsometry (ι := Fin (n + 1)) J₀)
    have hQB' := holderBoundOn_map_linearIsometry hQB J₂
    have hFB' := holderBoundOn_map_linearIsometry hFB JF
    have hHB' := holderBoundOn_map_linearIsometry hHB JH
    have hN : (Fintype.card (Fin (n + 1)) : ℝ≥0) = (↑(n + 1 : ℕ) : ℝ≥0) :=
      congrArg (fun m : ℕ => (m : ℝ≥0)) (Fintype.card_fin (n + 1))
    refine ⟨J₂ ∘ Q, JF ∘ F, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      have hy := hMap (hT hx)
      apply (agrees_at_lower_order_iff A _ _ _).2
      exact (congrArg Subtype.val (hQ x hx)).trans
        (linkHighSobolevProjection_val_of_high A (hqHigh _ hy))
    · intro x hx i
      have hy := hMap (hT hx)
      apply (agrees_at_lower_order_iff A _ _ _).2
      rw [rCylGradient_component]
      have h := congrArg Subtype.val (hF x hx i)
      have hFirst := @offSpine_chart_first_normed n (H s) inferInstance normedH qH (T x)
        ((hqHd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)) i
      change fderiv ℝ qC (T x) (spineBaseBasis n (spineBasisIndex n i)) =
        dirDeriv (coordDir n i) qH (chart (T x)) at hFirst
      have hGrad := (dirDeriv_linkHighSobolevProjection_val A hU hqHigh hq hy).1 (coordDir n i)
      rw [lowerLinkHighSobolevCLM_val, hev, he i, superlinearRadius_spineBase, hFirst,
        Submodule.coe_smul, hGrad] at h
      exact h
    · simpa only [hev] using hQB'
    · refine hFB'.mono ?_
      rw [hev, hN]
    · have hHB'' := hHB'.congr (show EqOn _ (fun x => rSqCylHessian q (chart (T x))) W from by
        intro x hx
        have hy := hMap (hT hx)
        apply PiLp.ext
        intro i
        apply PiLp.ext
        intro j
        rw [rSqCylHessian_component]
        change (superlinearRadius (e 0) (T x) ^ 2 •
          fderiv ℝ (fun y => fderiv ℝ qC y (e j)) (T x) (e i)).val = _
        have hSecond := @offSpine_chart_second_normed n (H s) inferInstance normedH qH (T x)
          (hqHd.contDiffAt (hU.mem_nhds hy)) i j
        change fderiv ℝ (fun y => fderiv ℝ qC y (spineBaseBasis n (spineBasisIndex n j)))
          (T x) (spineBaseBasis n (spineBasisIndex n i)) =
            dirDeriv (coordDir n i) (dirDeriv (coordDir n j) qH) (chart (T x)) at hSecond
        have hHess := (dirDeriv_linkHighSobolevProjection_val A hU hqHigh hq hy).2 (coordDir n i) (coordDir n j)
        rw [hev, he i, he j, superlinearRadius_spineBase, hSecond, Submodule.coe_smul, hHess])
      simpa only [hev, hN] using hHB''
  · exact ⟨0, fun A hA => (hModel ⟨A, hA⟩).elim⟩

end

end Schauder.Analyticity
