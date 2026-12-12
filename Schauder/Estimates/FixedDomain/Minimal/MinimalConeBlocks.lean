import Schauder.Estimates.FixedDomain.Minimal.MinimalConeProductNorm
import Schauder.Estimates.FixedDomain.Minimal.MinimalRadialProduct
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorDerivative
import Schauder.Estimates.Exceptional.ExceptionalModeSum

/-! Assemble the full conical derivative norm from the normalized cylinder jets. -/

namespace Schauder

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal InnerProductSpace

open private cylHolder_eq_of_eqOn from Schauder.Estimates.Exceptional.ExceptionalModeSum

noncomputable section

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private theorem norm_lowerLinkSobolevCLM_le_one
    (A : LinkAtlas l Γ) {a b : ℕ} (h : a ≤ b) :
    ‖lowerLinkSobolevCLM A h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖restrictLinkJetCLM A h u.val‖ ≤ 1 * ‖u.val‖
  rw [one_mul]
  exact norm_restrictLinkJetCLM_apply_le A h u.val

private theorem linkJetComponent_lower (A : LinkAtlas l Γ) {t m : ℕ} (h : t ≤ m)
    (u : LinkSobolev A m) (j : ℕ) (hj : j ≤ t) (i : Fin A.count) (a : Fin j → Fin d) :
    linkJetComponent A (lowerLinkSobolevCLM A h u) j hj i a =
      linkJetComponent A u j (hj.trans h) i a := by
  simp only [linkJetComponent, lowerLinkSobolevCLM_val, lowerLinkJet]

private theorem norm_cone_radial_projection_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    ‖(PiLp.proj 2 (fun _ : Fin (n + 1) => E) 0 :
      PiLp 2 (fun _ : Fin (n + 1) => E) →L[ℝ] E)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  change ‖v 0‖ ≤ ‖v‖
  exact PiLp.norm_apply_le v 0

set_option maxHeartbeats 800000 in
/-- The conical gradient and weighted Hessian are controlled by the three
normalized cylinder jets in their respective angular Sobolev orders. -/
theorem exists_coneAngularBlocks_of_normalized_jets_on_with_hessian
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s)
    (Lmetric : LinkSobolev A s →L[ℝ] LinkTensorSobolev A 2 s)
    (hmetricNorm : ‖Lmetric‖ ≤ (d : ℝ))
    (hmetric : ∀ (u : LinkSobolev A s) (i : Fin A.count) (a : Fin 2 → Fin d),
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        linkTensorValueComponent A (Lmetric u) i a x =
          ⟪(projectedTangentCoord (A.param i x) (a 0)).val,
            (projectedTangentCoord (A.param i x) (a 1)).val⟫_ℝ •
          linkJetComponent A u 0 (Nat.zero_le s) i Fin.elim0 x)
    (α : ℝ≥0) {R S : ℝ} (hRS : R ≤ S) (z q : Point n → LinkSobolev A s)
    (hq : ContDiffOn ℝ 2 q (cylinder n S))
    (hz : EqOn z (fun p => p.1 • q p) (cylinder n S))
    (Q : Point n → LinkSobolev A (s + 2))
    (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1)))
    (hQ : ∀ p ∈ cylinder n R,
      agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p))
    (hG : ∀ p ∈ cylinder n R,
      agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) :
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R, has_cone_angular_blocks A hs₂ z q p (U p) (M p) (H p)) ∧
      (∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
        Lmetric (dirDeriv (radialDir n) z p)) ∧
      (let grad := fun p => WithLp.toLp 2 (cylGradient z p, U p)
       let hess := fun p => WithLp.toLp 2
         (weightedHessian z p, WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))
       cylHolder α R q + cylHolder α R grad + cylHolder α R hess ≤
         ((d : ℝ≥0∞) + 5) *
           (cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q))) := by
  let J := Fin (n + 1)
  let E := LinkSobolev A s
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : J => E)) := PiLp.normedSpace 2 ℝ (fun _ : J => E)
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : J => LinkSobolev A (s + 1))) :=
    PiLp.normedSpace 2 ℝ (fun _ : J => LinkSobolev A (s + 1))
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : J => LinkTensorSobolev A 1 s)) :=
    PiLp.normedSpace 2 ℝ (fun _ : J => LinkTensorSobolev A 1 s)
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : J => PiLp 2 (fun _ : J => E))) :=
    PiLp.normedSpace 2 ℝ (fun _ : J => PiLp 2 (fun _ : J => E))
  let Lq := lowerLinkSobolevCLM A (show s ≤ s + 2 by omega)
  let Lg := lowerLinkSobolevCLM A (show s ≤ s + 1 by omega)
  let L12 := lowerLinkSobolevCLM A (show s + 1 ≤ s + 2 by omega)
  let T₁ := linkTensorDerivativeCLM A hsphere 1 s
  let T₂ := linkTensorDerivativeCLM A hsphere 2 s
  let U := (T₁.comp L12) ∘ Q
  let M := mapCoordinateArrayCLM J T₁ ∘ G
  let g := mapCoordinateArrayCLM J Lg ∘ G
  let rad := radialArrayCLM n E
  let rad0 : PiLp 2 (fun _ : J => E) →L[ℝ] E := PiLp.proj 2 (fun _ : J => E) 0
  let v := q + (rad0 ∘ g)
  let H := (T₂ ∘ Q) + (Lmetric ∘ v)
  have hopen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hsub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  have hQeq (p : Point n) (hp : p ∈ cylinder n R) : Lq (Q p) = q p :=
    (agrees_at_lower_order_iff A _ _ _).1 (hQ p hp)
  have hGeq (p : Point n) (hp : p ∈ cylinder n R) : g p = rCylGradient q p := by
    apply PiLp.ext
    intro j
    change mapCoordinateArrayCLM J Lg (G p) j = _
    rw [mapCoordinateArrayCLM_apply]
    exact (agrees_at_lower_order_iff A _ _ _).1 (hG p hp j)
  have hgrad (p : Point n) (hp : p ∈ cylinder n R) :
      cylGradient z p = g p + rad (q p) := by
    rw [hGeq p hp]
    exact (cylinder_jets_eq_of_radial_smul hopen hq hz (hsub hp)).1
  have hgradj (p : Point n) (hp : p ∈ cylinder n R) (j : J) :
      dirDeriv (coordDir n j) z p = g p j + (if j = 0 then q p else 0) := by
    change cylGradient z p j = _
    have h := congrArg (fun b : PiLp 2 (fun _ : J => E) => b j) (hgrad p hp)
    simpa only [PiLp.add_apply, radialArrayCLM_apply, rad] using h
  have hveq (p : Point n) (hp : p ∈ cylinder n R) :
      v p = dirDeriv (radialDir n) z p := by
    have h := hgradj p hp 0
    change dirDeriv (radialDir n) z p = g p 0 + (if (0 : J) = 0 then q p else 0) at h
    change q p + g p 0 = _
    rw [h, ite_eq_left rfl, add_comm]
  have hExact (p : Point n) (hp : p ∈ cylinder n R) :
      H p = T₂ (Q p) + Lmetric (dirDeriv (radialDir n) z p) := by
    change T₂ (Q p) + Lmetric (v p) = _
    rw [hveq p hp]
  refine ⟨U, M, H, ?_, hExact, ?_⟩
  · intro p hp i
    have hU (a : Fin 1 → Fin d) :
        linkTensorValueComponent A (U p) i a =
          linkJetComponent A (q p) 1 (by omega) i a := by
      change linkTensorValueComponent A (linkTensorDerivativeCLM A hsphere 1 s (L12 (Q p))) i a = _
      rw [linkTensorValueComponent_linkTensorDerivativeCLM, linkJetComponent_lower]
      rw [← hQeq p hp]
      exact (linkJetComponent_lower A _ (Q p) 1 _ i a).symm
    have hM (j : J) (a : Fin 1 → Fin d) :
        ∀ᵐ x ∂(volume : Measure (Vec l)),
          linkTensorValueComponent A (M p j) i a x =
            linkJetComponent A (dirDeriv (coordDir n j) z p) 1 (by omega) i a x -
              (if j = 0 then linkJetComponent A (q p) 1 (by omega) i a x else 0) := by
      have hm : linkTensorValueComponent A (M p j) i a =
          linkJetComponent A (g p j) 1 (by omega) i a := by
        change linkTensorValueComponent A (mapCoordinateArrayCLM J T₁ (G p) j) i a = _
        rw [mapCoordinateArrayCLM_apply]
        change linkTensorValueComponent A (linkTensorDerivativeCLM A hsphere 1 s (G p j)) i a = _
        rw [linkTensorValueComponent_linkTensorDerivativeCLM]
        change _ = linkJetComponent A (lowerLinkSobolevCLM A _ (G p j)) 1 _ i a
        exact (linkJetComponent_lower A _ (G p j) 1 _ i a).symm
      have hg : g p j = dirDeriv (coordDir n j) z p - (if j = 0 then q p else 0) := by
        rw [hgradj p hp j, add_sub_cancel_right]
      simp only [hm, hg]
      by_cases hj : j = 0
      · simp only [ite_eq_left hj]
        have hs₁ : 1 ≤ s := by omega
        let u := linkJetComponent A (dirDeriv (coordDir n j) z p) 1 hs₁ i a
        let w := linkJetComponent A (q p) 1 hs₁ i a
        change ∀ᵐ x ∂(volume : Measure (Vec l)), (u - w) x = u x - w x
        filter_upwards [Lp.coeFn_sub u w] with x hx
        simpa only [Pi.sub_apply] using hx
      · simp [hj]
    have hH (a : Fin 2 → Fin d) :
        ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
          linkTensorValueComponent A (H p) i a x =
            linkJetComponent A (q p) 2 hs₂ i a x +
            ⟪(projectedTangentCoord (A.param i x) (a 0)).val,
              (projectedTangentCoord (A.param i x) (a 1)).val⟫_ℝ •
              linkJetComponent A (dirDeriv (radialDir n) z p) 0 (Nat.zero_le s) i Fin.elim0 x := by
      have hcomp : linkTensorValueComponent A (T₂ (Q p)) i a =
          linkJetComponent A (q p) 2 hs₂ i a := by
        change linkTensorValueComponent A (linkTensorDerivativeCLM A hsphere 2 s (Q p)) i a = _
        rw [linkTensorValueComponent_linkTensorDerivativeCLM, ← hQeq p hp]
        exact (linkJetComponent_lower A _ (Q p) 2 hs₂ i a).symm
      have hadd : linkTensorValueComponent A (H p) i a =
          linkTensorValueComponent A (T₂ (Q p)) i a +
          linkTensorValueComponent A (Lmetric (v p)) i a := rfl
      rw [hadd]
      filter_upwards [Lp.coeFn_add (linkTensorValueComponent A (T₂ (Q p)) i a)
          (linkTensorValueComponent A (Lmetric (v p)) i a), hmetric (v p) i a] with x hx hm hcell
      rw [Pi.add_apply] at hx
      rw [hx, hcomp, hm hcell, hveq p hp]
    filter_upwards [ae_all_iff.mpr (fun j : J => ae_all_iff.mpr (hM j)),
      ae_all_iff.mpr hH] with x hxM hxH hcell
    exact ⟨fun a => congrArg (fun w : Lp (Vec d) 2 (volume : Measure (Vec l)) => w x) (hU a),
      hxM, fun a => hxH a hcell⟩
  · let a := cylHolder α R Q
    let b := cylHolder α R G
    let c := cylHolder α R (rSqCylHessian q)
    let rr := radialArrayCLM n (PiLp 2 (fun _ : J => E))
    let rc := mapCoordinateArrayCLM J rad
    have hqB : cylHolder α R q ≤ a := by
      rw [cylHolder_eq_of_eqOn α R (fun p hp => (hQeq p hp).symm : EqOn q (Lq ∘ Q) (cylinder n R))]
      exact cylHolder_comp_contraction_le _ (norm_lowerLinkSobolevCLM_le_one A _) _ _ _
    have hgB : cylHolder α R g ≤ b :=
      cylHolder_comp_contraction_le (mapCoordinateArrayCLM J Lg)
        ((norm_mapCoordinateArrayCLM_le (I := J) Lg).trans
          (norm_lowerLinkSobolevCLM_le_one A _)) α R G
    have hUB : cylHolder α R U ≤ a := by
      apply cylHolder_comp_contraction_le
      calc
        ‖T₁.comp L12‖ ≤ ‖T₁‖ * ‖L12‖ := T₁.opNorm_comp_le L12
        _ ≤ 1 := (mul_le_mul (norm_linkTensorDerivativeCLM_le A hsphere 1 s)
          (norm_lowerLinkSobolevCLM_le_one A _) (norm_nonneg L12) zero_le_one).trans_eq (one_mul _)
    have hMB : cylHolder α R M ≤ b :=
      cylHolder_comp_contraction_le (mapCoordinateArrayCLM J T₁)
        ((norm_mapCoordinateArrayCLM_le (I := J) T₁).trans
          (norm_linkTensorDerivativeCLM_le A hsphere 1 s)) α R G
    have hvB : cylHolder α R v ≤ a + b :=
      (cylHolder_add_le α R _ _).trans (add_le_add hqB
        ((cylHolder_comp_contraction_le rad0 (norm_cone_radial_projection_le n) α R g).trans hgB))
    have hHB : cylHolder α R H ≤ a + (d : ℝ≥0∞) * (a + b) := by
      apply (cylHolder_add_le α R _ _).trans
      refine add_le_add (cylHolder_comp_contraction_le T₂
        (norm_linkTensorDerivativeCLM_le _ _ _ _) α R Q) ?_
      exact (cylHolder_comp_clm_le Lmetric (B := (d : ℝ≥0)) (by exact_mod_cast hmetricNorm) α R v).trans
        (by simpa only [ENNReal.coe_natCast] using mul_le_mul_right hvB (d : ℝ≥0∞))
    have hz₁ : cylHolder α R (cylGradient z) ≤ b + a := by
      rw [cylHolder_eq_of_eqOn α R (hgrad : EqOn (cylGradient z) (g + (rad ∘ q)) (cylinder n R))]
      exact (cylHolder_add_le α R _ _).trans (add_le_add hgB
        ((cylHolder_comp_contraction_le rad (norm_radialArrayCLM_le n E) α R q).trans hqB))
    have hz₂ : cylHolder α R (weightedHessian z) ≤ c + b + b := by
      have heq : EqOn (weightedHessian z)
          (rSqCylHessian q + (rr ∘ g) + (rc ∘ g)) (cylinder n R) := by
        intro p hp
        rw [(cylinder_jets_eq_of_radial_smul hopen hq hz (hsub hp)).2, ← hGeq p hp]
        rfl
      rw [cylHolder_eq_of_eqOn α R heq]
      have hrB := (cylHolder_comp_contraction_le rr (norm_radialArrayCLM_le n _) α R g).trans hgB
      have hcB := (cylHolder_comp_contraction_le rc
        ((norm_mapCoordinateArrayCLM_le (I := J) rad).trans
          (norm_radialArrayCLM_le n E)) α R g).trans hgB
      exact (cylHolder_add_le α R _ _).trans
        (add_le_add ((cylHolder_add_le α R _ _).trans (add_le_add le_rfl hrB)) hcB)
    have hGrad := (cylHolder_withLp_pair_le α R (cylGradient z) U).trans (add_le_add hz₁ hUB)
    have hHess := (cylHolder_withLp_pair_le α R (weightedHessian z) _).trans
      (add_le_add hz₂ ((cylHolder_withLp_pair_le α R M _).trans
        (add_le_add hMB ((cylHolder_withLp_pair_le α R M H).trans (add_le_add hMB hHB)))))
    apply (add_le_add (add_le_add hqB hGrad) hHess).trans
    let D : ℝ≥0∞ := d
    change a + (b + a + a) + (c + b + b + (b + (b + (a + D * (a + b))))) ≤
      (D + 5) * (a + b + c)
    calc
      _ = D * (a + b) + (4 * a + 5 * b + c) := by simp only [two_mul, show (4 : ℝ≥0∞) = 2 + 2 by norm_num,
          show (5 : ℝ≥0∞) = 2 + 2 + 1 by norm_num, add_mul, one_mul]; ac_rfl
      _ ≤ D * (a + b + c) + (5 * a + 5 * b + 5 * c) := by
        have ha : (4 : ℝ≥0∞) * a ≤ 5 * a := mul_le_mul_left (by norm_num) a
        have hc : c ≤ 5 * c := by
          simpa only [one_mul] using (mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 5 by norm_num) c)
        exact add_le_add (mul_le_mul_right le_self_add D) (add_le_add (add_le_add ha le_rfl) hc)
      _ = _ := by
        simp only [add_mul, mul_add]
        ac_rfl

/-- The selected conical blocks and their mixed estimate. -/
theorem exists_coneAngularBlocks_of_normalized_jets_on
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s)
    (Lmetric : LinkSobolev A s →L[ℝ] LinkTensorSobolev A 2 s)
    (hmetricNorm : ‖Lmetric‖ ≤ (d : ℝ))
    (hmetric : ∀ (u : LinkSobolev A s) (i : Fin A.count) (a : Fin 2 → Fin d),
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        linkTensorValueComponent A (Lmetric u) i a x =
          ⟪(projectedTangentCoord (A.param i x) (a 0)).val,
            (projectedTangentCoord (A.param i x) (a 1)).val⟫_ℝ •
          linkJetComponent A u 0 (Nat.zero_le s) i Fin.elim0 x)
    (α : ℝ≥0) {R S : ℝ} (hRS : R ≤ S) (z q : Point n → LinkSobolev A s)
    (hq : ContDiffOn ℝ 2 q (cylinder n S))
    (hz : EqOn z (fun p => p.1 • q p) (cylinder n S))
    (Q : Point n → LinkSobolev A (s + 2))
    (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1)))
    (hQ : ∀ p ∈ cylinder n R,
      agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p))
    (hG : ∀ p ∈ cylinder n R,
      agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) :
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R, has_cone_angular_blocks A hs₂ z q p (U p) (M p) (H p)) ∧
      (let grad := fun p => WithLp.toLp 2 (cylGradient z p, U p)
       let hess := fun p => WithLp.toLp 2
         (weightedHessian z p, WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))
       cylHolder α R q + cylHolder α R grad + cylHolder α R hess ≤
         ((d : ℝ≥0∞) + 5) *
           (cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q))) := by
  obtain ⟨U,M,H,hBlocks,_,hBounds⟩ :=
    exists_coneAngularBlocks_of_normalized_jets_on_with_hessian A hsphere hs₂ Lmetric hmetricNorm hmetric α hRS z q hq hz Q G hQ hG
  exact ⟨U,M,H,hBlocks,hBounds⟩


/-- The unit-cylinder form of the conical jet reconstruction. -/
theorem exists_coneAngularBlocks_of_normalized_jets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s)
    (Lmetric : LinkSobolev A s →L[ℝ] LinkTensorSobolev A 2 s)
    (hmetricNorm : ‖Lmetric‖ ≤ (d : ℝ))
    (hmetric : ∀ (u : LinkSobolev A s) (i : Fin A.count) (a : Fin 2 → Fin d),
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        linkTensorValueComponent A (Lmetric u) i a x =
          ⟪(projectedTangentCoord (A.param i x) (a 0)).val,
            (projectedTangentCoord (A.param i x) (a 1)).val⟫_ℝ •
          linkJetComponent A u 0 (Nat.zero_le s) i Fin.elim0 x)
    (α : ℝ≥0) (z q : Point n → LinkSobolev A s)
    (hq : ContDiffOn ℝ 2 q (cylinder n 1))
    (hz : EqOn z (fun p => p.1 • q p) (cylinder n 1))
    (Q : Point n → LinkSobolev A (s + 2))
    (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1)))
    (hQ : ∀ p ∈ cylinder n (1 / 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p))
    (hG : ∀ p ∈ cylinder n (1 / 2),
      agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) :
    let R : ℝ := 1 / 2
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R, has_cone_angular_blocks A hs₂ z q p (U p) (M p) (H p)) ∧
      (let grad := fun p => WithLp.toLp 2 (cylGradient z p, U p)
       let hess := fun p => WithLp.toLp 2
         (weightedHessian z p, WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))
       cylHolder α R q + cylHolder α R grad + cylHolder α R hess ≤
         ((d : ℝ≥0∞) + 5) *
           (cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q))) :=
  exists_coneAngularBlocks_of_normalized_jets_on A hsphere hs₂ Lmetric hmetricNorm hmetric α
    (show (1 / 2 : ℝ) ≤ 1 by norm_num) z q hq hz Q G hQ hG

end

end Schauder
