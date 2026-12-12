import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalGaugeSmallness
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators

/-! # The value and first derivative of the actual normalized Simon gauge -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

open private hasFDerivAt_spineRescale from Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators
open private norm_le_of_physicalAnnularHolderNorm_le_at from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option cleanup.letToHave false in
set_option maxHeartbeats 850000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The first gauge jet on a unit annular ball is small for the same normalized
fields that decode to the physical slice. The center amplitude cancels the
radial dilation in its derivative. The label retains the dilation factor,
which is controlled by comparability to the physical radial coordinate. -/
theorem SimonPhysicalSlice.norm_solvedGauge_firstJet_le
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : τ ≤ 1) (hσ : 0 ≤ σ) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {s : ℕ} {H : ℝ} (hH : 0 ≤ H) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H * ε))
    (c : SimonAnnularCenter n τ) {η δ E : ℝ}
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val E)
    (hG : EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge)
      (physicalAnnularBaseBall c.val)) :
    ∀ e ∈ ball ((1,0) : Point n) (1/8),
      ‖u.gauge e‖ ≤ 2 * ((H + 2*C) * ε) ∧
      ‖fderiv ℝ u.gauge e‖ ≤ (H + 2*C) * ε := by
  let e₀ : Point n := (1,0)
  let S := ball e₀ (1/8)
  let ρ := c.val.1
  let y := c.val.2
  let T := spineRescale y ρ
  let L := fderiv ℝ Φ y
  let a := (q c.spine).center
  let β := (q c.spine).label
  let D := frozenCenterDerivative L a
  let U := (H + 2*C) * ε
  let centerError (p : Point n) := (P.gauge p).1 - annularFrozenCenter c.val (Φ y) L a p
  let labelError (p : Point n) := (P.gauge p).2 - β
  have hρ : 0 < ρ := c.property.1.1
  have hρ₁ : ρ ≤ 1 := by linarith only [c.property.1.2, hτ]
  have hU : 0 ≤ U := mul_nonneg (by positivity) hε
  have hE : 0 ≤ C * ε := mul_nonneg hC hε
  have hEρ : 0 ≤ (C * ε) * ρ ^ σ := mul_nonneg hE (Real.rpow_nonneg hρ.le _)
  have hEρ₁ : (C * ε) * ρ ^ σ ≤ C * ε :=
    mul_le_of_le_one_right hE (Real.rpow_le_one hρ.le hρ₁ hσ)
  have hF := hfrozen.1 c.spine
  have hDa : ‖L‖ + ‖a‖ ≤ H * ε := by
    change ‖smoothLinkSobolev A hsphere (s+2) (χ c.spine)‖ + ‖a‖ + ‖L‖ + ‖β‖ ≤ _ at hF
    linarith only [hF, norm_nonneg (smoothLinkSobolev A hsphere (s+2) (χ c.spine)), norm_nonneg β]
  have hD : ‖D‖ ≤ H * ε := (norm_frozenCenterDerivative_le L a).trans hDa
  have hphys {e : Point n} (he : e ∈ S) : T e ∈ physicalAnnularBaseBall c.val := by
    rw [← image_spineRescale_unitBaseBall hρ]
    exact mem_image_of_mem _ he
  have heq {e : Point n} (he : e ∈ S) :
      P.gauge (T e) = (Φ y + ρ • (u.gauge e).1, (u.gauge e).2) :=
    (hG (hphys he)).trans (physicalAnnularGauge_spineRescale hρ.ne' (Φ y) u.gauge e)
  have hGAt {p : Point n} (hp : p ∈ physicalAnnularBaseBall c.val) :
      DifferentiableAt ℝ P.gauge p := by
    have hmem : p ∈ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val :=
      mem_iUnion.mpr ⟨c,hp⟩
    have hopen := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
    exact (P.gauge_smooth.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hDeriv (e : Point n) (he : e ∈ S) : ‖fderiv ℝ u.gauge e‖ ≤ U := by
    let p := T e
    have hp : p ∈ physicalAnnularBaseBall c.val := hphys he
    have hpRad : 0 < p.1 := radial_pos_of_mem_physicalAnnularBaseBall hρ hp
    have hdist : dist e.1 1 < 1 / 8 :=
      (le_max_left (dist e.1 1) (dist e.2 0)).trans_lt (by
        simpa only [S, e₀, mem_ball, Prod.dist_eq] using he)
    have hrad : ρ ≤ 2 * p.1 := by
      have hAbs : |e.1 - 1| < 1 / 8 := by simpa only [Real.dist_eq] using hdist
      have heLow := (abs_sub_lt_iff.mp hAbs).2
      change ρ ≤ 2 * (ρ * e.1)
      have h := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * e.1 by linarith only [heLow]) hρ.le
      linarith only [show ρ ≤ ρ * (2 * e.1) by simpa only [mul_one] using h]
    have hest := P.gauge_estimate c 0 le_rfl (by norm_num)
    have hcenter : ‖fderiv ℝ centerError p‖ ≤ C * ε := by
      have h := norm_le_of_physicalAnnularHolderNorm_le_at hEρ (hest.1 0 (Nat.zero_le 1)) hp
      simp only [pow_zero, one_smul] at h
      change ‖iteratedFDeriv ℝ 1 centerError p‖ ≤ (C * ε) * ρ ^ σ at h
      rw [norm_iteratedFDeriv_one] at h
      exact h.trans hEρ₁
    let labelJet := p.1 • iteratedFDeriv ℝ 1 labelError p
    have hlabelJet : ‖labelJet‖ ≤ C * ε := by
      have h := norm_le_of_physicalAnnularHolderNorm_le_at hEρ (hest.2 1 (by norm_num)) hp
      simp only [pow_one] at h
      exact h.trans hEρ₁
    have hlabel (x : Point n) : p.1 * ‖fderiv ℝ labelError p x‖ ≤ (C * ε) * ‖x‖ := by
      have h := (labelJet.le_opNorm (fun _ => x)).trans
        (mul_le_mul_of_nonneg_right hlabelJet (Finset.prod_nonneg fun _ _ => norm_nonneg _))
      simpa only [labelJet, smul_apply, iteratedFDeriv_one_apply,
        Fin.prod_univ_one, norm_smul, Real.norm_of_nonneg hpRad.le] using h
    have hball : ∀ᶠ x in 𝓝 e, x ∈ S := isOpen_ball.mem_nhds he
    have hCEq : (fun x => (u.gauge x).1) =ᶠ[𝓝 e] fun x => ρ⁻¹ • centerError (T x) + D x := by
      filter_upwards [hball] with x hx
      change (u.gauge x).1 = ρ⁻¹ • ((P.gauge (T x)).1 -
        annularFrozenCenter c.val (Φ y) L a (T x)) + D x
      rw [heq hx, annularFrozenCenter_spineRescale, frozenCenterDerivative_apply]
      simp only [add_sub_add_left_eq_sub]
      change (u.gauge x).1 = ρ⁻¹ • (ρ • (u.gauge x).1 - ρ • (L x.2 + x.1 • a)) + (L x.2 + x.1 • a)
      rw [← smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul, sub_add_cancel]
    have hLEq : (fun x => (u.gauge x).2) =ᶠ[𝓝 e] fun x => labelError (T x) + β := by
      filter_upwards [hball] with x hx
      simp only [labelError, sub_add_cancel, heq hx]
    have hT := hasFDerivAt_spineRescale y ρ e
    have hDC : DifferentiableAt ℝ centerError p :=
      (hGAt hp).fst.sub (hasFDerivAt_annularFrozenCenter c.val p (Φ y) L a).differentiableAt
    have hDL : DifferentiableAt ℝ labelError p := (hGAt hp).snd.sub_const β
    have hcenterComp := (hDC.hasFDerivAt.comp e hT).const_smul ρ⁻¹
    have hcenterMap : ρ⁻¹ • (fderiv ℝ centerError p).comp
        (ρ • ContinuousLinearMap.id ℝ (Point n)) = fderiv ℝ centerError p := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    rw [hcenterMap] at hcenterComp
    have hunitCenter := (hcenterComp.add D.hasFDerivAt).congr_of_eventuallyEq hCEq
    have hlabelComp := (hDL.hasFDerivAt.comp e hT).add_const β
    have hlabelMap : (fderiv ℝ labelError p).comp
        (ρ • ContinuousLinearMap.id ℝ (Point n)) = ρ • fderiv ℝ labelError p := by
      apply ContinuousLinearMap.ext
      intro x
      simp only [smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.id_apply, map_smul]
    rw [hlabelMap] at hlabelComp
    have hunitLabel := hlabelComp.congr_of_eventuallyEq hLEq
    have hcenterD : ‖fderiv ℝ centerError p + D‖ ≤ U := by
      have h := (norm_add_le (fderiv ℝ centerError p) D).trans (add_le_add hcenter hD)
      exact h.trans (by dsimp only [U]; nlinarith only [hE])
    have hlabelD (x : Point n) : ‖(ρ • fderiv ℝ labelError p) x‖ ≤ U * ‖x‖ := by
      change ‖ρ • fderiv ℝ labelError p x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hρ.le]
      calc
        _ ≤ (2 * p.1) * ‖fderiv ℝ labelError p x‖ :=
          mul_le_mul_of_nonneg_right hrad (norm_nonneg _)
        _ ≤ 2 * ((C * ε) * ‖x‖) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hlabel x) (by norm_num)
        _ ≤ U * ‖x‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp only [U]; nlinarith only [mul_nonneg hH hε])
            (norm_nonneg x)
    have hunit := hunitCenter.prodMk hunitLabel
    change HasFDerivAt u.gauge
      ((fderiv ℝ centerError p + D).prod (ρ • fderiv ℝ labelError p)) e at hunit
    letI : ContinuousSMul ℝ (Vec d × ↥(linkDegreeOneSubspace A k)) := Prod.continuousSMul
    have hunitEq : fderiv ℝ u.gauge e =
        (fderiv ℝ centerError p + D).prod (ρ • fderiv ℝ labelError p) := hunit.fderiv
    rw [hunitEq]
    apply ContinuousLinearMap.opNorm_le_bound _ hU
    intro x
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, max_le_iff]
    exact ⟨((fderiv ℝ centerError p + D).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hcenterD (norm_nonneg x)), hlabelD x⟩
  have he₀ : e₀ ∈ S := mem_ball_self (by norm_num)
  have hTe₀ : T e₀ = c.val := by simp only [T, y, ρ, e₀, spineRescale, mul_one, smul_zero, add_zero, Prod.eta]
  have hAnchor : ‖u.gauge e₀‖ ≤ U := by
    have h := P.gaugeSmallness hτ hσ hε hC hfrozen c.spine c.property.1
    have hre : P.gauge c.val = (Φ y + ρ • (u.gauge e₀).1, (u.gauge e₀).2) :=
      (congrArg P.gauge hTe₀.symm).trans (heq he₀)
    change ‖(P.gauge c.val).1 - Φ y‖ / ρ + ‖(P.gauge c.val).2‖ ≤ U at h
    rw [hre] at h
    simp only [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hρ.le, mul_div_cancel_left₀ _ hρ.ne'] at h
    rw [Prod.norm_def, max_le_iff]
    exact ⟨by linarith only [h, norm_nonneg (u.gauge e₀).2],
      by linarith only [h, norm_nonneg (u.gauge e₀).1]⟩
  have hdiff (e : Point n) (he : e ∈ S) : DifferentiableAt ℝ u.gauge e := by
    have hCore := (closedBall_subset_unitAnnulusNormalizedBase n) (ball_subset_closedBall he)
    exact (u.gauge_smooth.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds hCore)).differentiableAt (by simp)
  intro e he
  have hStep := (convex_ball e₀ (1/8)).norm_image_sub_le_of_norm_fderiv_le hdiff hDeriv he₀ he
  have hDist : ‖e - e₀‖ ≤ 1 :=
    ((by simpa only [dist_eq_norm] using mem_ball.mp he : ‖e - e₀‖ < 1/8).le).trans (by norm_num)
  refine ⟨?_,hDeriv e he⟩
  calc
    ‖u.gauge e‖ = ‖(u.gauge e - u.gauge e₀) + u.gauge e₀‖ := by rw [sub_add_cancel]
    _ ≤ ‖u.gauge e - u.gauge e₀‖ + ‖u.gauge e₀‖ := norm_add_le _ _
    _ ≤ U * ‖e - e₀‖ + U := add_le_add hStep hAnchor
    _ ≤ U * 1 + U := add_le_add (mul_le_mul_of_nonneg_left hDist hU) le_rfl
    _ = 2 * U := by ring

end Schauder.Analyticity
