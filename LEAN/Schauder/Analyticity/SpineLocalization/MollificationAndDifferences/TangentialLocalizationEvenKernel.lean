import Schauder.Basic

/-!
# First-order Taylor cancellation for an even tangential kernel
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Averaging any linear term against an even kernel on a centered ball gives zero. -/
theorem setIntegral_evenKernel_smul_linear (ℓ : ℝ) (K : Vec n → ℝ)
    (hEven : ∀ a, K (-a) = K a) (L : Vec n →L[ℝ] E) :
    (∫ a in Metric.closedBall (0 : Vec n) ℓ, K a • L a) = 0 := by
  let D := Metric.closedBall (0 : Vec n) ℓ
  let I := ∫ a in D, K a • L a
  have hNeg : (fun a : Vec n => -a) ⁻¹' D = D := by
    ext a
    simp only [Set.mem_preimage, D, Metric.mem_closedBall, dist_zero_right, norm_neg]
  have hChange := (Measure.measurePreserving_neg (volume : Measure (Vec n))).setIntegral_preimage_emb
    (Homeomorph.neg (Vec n)).measurableEmbedding (fun a => K a • L a) D
  rw [hNeg] at hChange
  have hI : I = -I := hChange.symm.trans (by
    simp only [hEven, map_neg, smul_neg, integral_neg, I])
  change I = 0
  apply smul_right_injective E (by norm_num : (2 : ℝ) ≠ 0)
  change (2 : ℝ) • I = (2 : ℝ) • (0 : E)
  rw [two_smul, smul_zero]
  exact (congrArg (fun x => I + x) hI).trans (add_neg_cancel I)

variable [CompleteSpace E]

/-- Subtracting the average against a nonnegative, unit-mass even kernel
leaves only the first-order Taylor remainder. The Hölder estimate on the
derivative is needed only for increments from the center. -/
theorem norm_sub_evenKernel_average_le (y : Vec n) {ℓ α B : ℝ}
    (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (K : Vec n → ℝ) (hK : Continuous K) (hEven : ∀ a, K (-a) = K a)
    (hNonneg : ∀ a ∈ Metric.closedBall (0 : Vec n) ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall (0 : Vec n) ℓ, K a) = 1)
    (g : Vec n → E)
    (hg : ∀ x ∈ Metric.closedBall y ℓ, DifferentiableAt ℝ g x)
    (hHolder : ∀ x ∈ Metric.closedBall y ℓ,
      ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ B * ‖x - y‖ ^ α) :
    ‖g y - ∫ a in Metric.closedBall (0 : Vec n) ℓ, K a • g (y + a)‖ ≤ B * ℓ ^ (1 + α) := by
  let D := Metric.closedBall (0 : Vec n) ℓ
  let L := fderiv ℝ g y
  let G (x : Vec n) := g x - L (x - y)
  have hMap : MapsTo (fun a => y + a) D (Metric.closedBall y ℓ) := by
    intro a ha
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    simpa only [D, Metric.mem_closedBall, dist_zero_right] using ha
  have hG (x : Vec n) (hx : x ∈ Metric.closedBall y ℓ) :
      HasFDerivAt G (fderiv ℝ g x - L) x := by
    have hLin : HasFDerivAt (fun z => L (z - y)) L x := by
      simp only [map_sub]
      exact L.hasFDerivAt.sub_const (L y)
    exact (hg x hx).hasFDerivAt.sub hLin
  have hGB (x : Vec n) (hx : x ∈ Metric.closedBall y ℓ) :
      ‖fderiv ℝ G x‖ ≤ B * ℓ ^ α := by
    rw [(hG x hx).fderiv]
    have hd : ‖x - y‖ ≤ ℓ := by
      simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    exact (hHolder x hx).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hd hα) hB)
  have hPow : ℓ ^ (1 + α) = ℓ ^ α * ℓ := by
    rw [add_comm, Real.rpow_add_one' hℓ (by linarith only [hα])]
  have hErr (a : Vec n) (ha : a ∈ D) :
      ‖g y - g (y + a) + L a‖ ≤ B * ℓ ^ (1 + α) := by
    have hy : y ∈ Metric.closedBall y ℓ := Metric.mem_closedBall_self hℓ
    have ht := (convex_closedBall y ℓ).norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (hG x hx).differentiableAt) hGB hy (hMap ha)
    have he : g y - g (y + a) + L a = -(G (y + a) - G y) := by
      simp only [G, add_sub_cancel_left, sub_self, map_zero, sub_zero]
      abel
    have haB : ‖a‖ ≤ ℓ := by
      simpa only [D, Metric.mem_closedBall, dist_zero_right] using ha
    rw [he, norm_neg, hPow, ← mul_assoc]
    refine ht.trans ?_
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left haB (by positivity)
  have hgC : ContinuousOn g (Metric.closedBall y ℓ) :=
    fun x hx => (hg x hx).continuousAt.continuousWithinAt
  have hShift : ContinuousOn (fun a => g (y + a)) D :=
    hgC.comp (continuous_const.add continuous_id).continuousOn hMap
  have hConst : IntegrableOn (fun a => K a • g y) D :=
    (hK.smul continuous_const).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hMov : IntegrableOn (fun a => K a • g (y + a)) D :=
    (hK.continuousOn.smul hShift).integrableOn_compact (isCompact_closedBall _ _)
  have hLin : IntegrableOn (fun a => K a • L a) D :=
    (hK.smul L.continuous).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hAvg : (∫ a in D, K a • (g y - g (y + a) + L a)) =
      g y - ∫ a in D, K a • g (y + a) := by
    simp only [smul_add, smul_sub]
    change (∫ a in D, ((fun a => K a • g y) - (fun a => K a • g (y + a))) a + K a • L a) = _
    rw [integral_add (hConst.sub hMov) hLin]
    simp only [Pi.sub_apply]
    rw [integral_sub hConst hMov,
      integral_smul_const, hMass, one_smul,
      setIntegral_evenKernel_smul_linear ℓ K hEven L, add_zero]
  have hBoundInt : IntegrableOn (fun a => K a * (B * ℓ ^ (1 + α))) D :=
    (hK.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mul_const _
  change ‖g y - ∫ a in D, K a • g (y + a)‖ ≤ _
  rw [← hAvg]
  calc
    _ ≤ ∫ a in D, K a * (B * ℓ ^ (1 + α)) := by
      apply norm_integral_le_of_norm_le hBoundInt
      filter_upwards [ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with a ha
      rw [norm_smul, Real.norm_of_nonneg (hNonneg a ha)]
      exact mul_le_mul_of_nonneg_left (hErr a ha) (hNonneg a ha)
    _ = _ := by rw [integral_mul_const, hMass, one_mul]

set_option maxHeartbeats 600000 in
/-- On the smaller ball, the finite quotient of a `C²` function inherits
the second derivative's Hölder bound, with one factor of the direction's
norm. Applying the even-kernel estimate yields the gain at every nonzero
step fitting in the larger ball. -/
theorem norm_sub_evenKernel_average_diffQuot_le (y : Vec n) {t ℓ α B : ℝ}
    (ht : t ≠ 0) (v : Vec n)
    (hℓ : 0 ≤ ℓ) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (K : Vec n → ℝ) (hK : Continuous K) (hEven : ∀ a, K (-a) = K a)
    (hNonneg : ∀ a ∈ Metric.closedBall (0 : Vec n) ℓ, 0 ≤ K a)
    (hMass : (∫ a in Metric.closedBall (0 : Vec n) ℓ, K a) = 1)
    (u : Vec n → E)
    (hu : ∀ x ∈ Metric.closedBall y (ℓ + ‖t • v‖), ContDiffAt ℝ 2 u x)
    (hHolder : ∀ x ∈ Metric.closedBall y (ℓ + ‖t • v‖),
      ∀ z ∈ Metric.closedBall y (ℓ + ‖t • v‖),
        ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) z‖ ≤ B * ‖x - z‖ ^ α) :
    let g (x : Vec n) := t⁻¹ • (u (x + t • v) - u x)
    ‖g y - ∫ a in Metric.closedBall (0 : Vec n) ℓ, K a • g (y + a)‖ ≤
      (B * ‖v‖) * ℓ ^ (1 + α) := by
  intro g
  let w := t • v
  let Du := fderiv ℝ u
  have hy : y ∈ Metric.closedBall y ℓ := Metric.mem_closedBall_self hℓ
  have hInside (x : Vec n) (hx : x ∈ Metric.closedBall y ℓ)
      (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
      x + b • w ∈ Metric.closedBall y (ℓ + ‖w‖) := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdelta : x + b • w - y = (x - y) + b • w := by abel
    rw [hdelta]
    have hxB : ‖x - y‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hx
    refine (norm_add_le _ _).trans (add_le_add hxB ?_)
    rw [norm_smul, Real.norm_of_nonneg hb.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hb.2
  have hg (x : Vec n) (hx : x ∈ Metric.closedBall y ℓ) :
      HasFDerivAt g (t⁻¹ • (Du (x + w) - Du x)) x := by
    have hx₀ : x ∈ Metric.closedBall y (ℓ + ‖w‖) := by
      simpa only [zero_smul, add_zero] using hInside x hx 0 ⟨le_rfl, zero_le_one⟩
    have hx₁ : x + w ∈ Metric.closedBall y (ℓ + ‖w‖) := by
      simpa only [one_smul] using hInside x hx 1 ⟨zero_le_one, le_rfl⟩
    have hAt₀ := (hu x hx₀).differentiableAt (by norm_num)
    have hAt₁ := (hu (x + w) hx₁).differentiableAt (by norm_num)
    have hComp : HasFDerivAt (fun z => u (z + w)) (Du (x + w)) x := by
      have h := hAt₁.hasFDerivAt.comp x ((hasFDerivAt_id x).add_const w)
      change HasFDerivAt (fun z => u (z + w))
        ((Du (x + w)).comp (ContinuousLinearMap.id ℝ (Vec n))) x at h
      rwa [ContinuousLinearMap.comp_id] at h
    exact (hComp.sub hAt₀.hasFDerivAt).const_smul t⁻¹
  refine norm_sub_evenKernel_average_le y hℓ hα (mul_nonneg hB (norm_nonneg _))
    K hK hEven hNonneg hMass g (fun x hx => (hg x hx).differentiableAt) ?_
  intro x hx
  let H (b : ℝ) := Du (x + b • w) - Du (y + b • w)
  let D₂ (b : ℝ) := fderiv ℝ Du (x + b • w) - fderiv ℝ Du (y + b • w)
  have hAlong (z : Vec n) (hz : z ∈ Metric.closedBall y ℓ)
      (b : ℝ) (hb : b ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun b => Du (z + b • w)) (fderiv ℝ Du (z + b • w) w) b := by
    have hAt := ((hu (z + b • w) (hInside z hz b hb)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
    have hParam : HasDerivAt (fun b => z + b • w) w b := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id b).smul_const w).const_add z
    change HasDerivAt (Du ∘ fun b : ℝ => z + b • w) (fderiv ℝ Du (z + b • w) w) b
    have hDu : HasFDerivAt Du (fderiv ℝ Du (z + b • w)) (z + b • w) := hAt.hasFDerivAt
    exact hDu.comp_hasDerivAt b hParam
  have hStep : ‖H 1 - H 0‖ ≤ B * ‖x - y‖ ^ α * ‖w‖ := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun b => D₂ b w)
    · intro b hb
      exact ((hAlong x hx b hb).sub (hAlong y hy b hb)).hasDerivWithinAt
    · intro b hb
      have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1, hb.2.le⟩
      have hδ : x + b • w - (y + b • w) = x - y := by abel
      have hD₂ : ‖D₂ b‖ ≤ B * ‖x - y‖ ^ α := by
        simpa only [D₂, Du, hδ] using
          hHolder (x + b • w) (hInside x hx b hb') (y + b • w) (hInside y hy b hb')
      exact ((D₂ b).le_opNorm w).trans (mul_le_mul_of_nonneg_right hD₂ (norm_nonneg _))
  rw [(hg x hx).fderiv, (hg y hy).fderiv, ← smul_sub, norm_smul]
  have hDQ : Du (x + w) - Du x - (Du (y + w) - Du y) = H 1 - H 0 := by
    simp only [H, one_smul, zero_smul, add_zero]
    abel
  rw [hDQ]
  calc
    _ ≤ ‖t⁻¹‖ * (B * ‖x - y‖ ^ α * ‖w‖) :=
      mul_le_mul_of_nonneg_left hStep (norm_nonneg _)
    _ = (B * ‖v‖) * ‖x - y‖ ^ α := by
      dsimp [w]
      simp only [norm_smul, Real.norm_eq_abs, abs_inv]
      field_simp [(abs_pos.mpr ht).ne']

end Schauder.Analyticity
