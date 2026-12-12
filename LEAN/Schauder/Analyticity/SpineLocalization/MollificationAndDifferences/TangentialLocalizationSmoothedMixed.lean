import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationBlockNorms
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionJets
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotJets
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedJetBound

/-! The moved-kernel bound for the full mixed solution norm. -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal

noncomputable section

variable {l d n s : ℕ} {Γ : Set (Vec d)}
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def fstL2 : WithLp 2 (E × F) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E F).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap

private def sndL2 : WithLp 2 (E × F) →L[ℝ] F :=
  (ContinuousLinearMap.snd ℝ E F).comp (WithLp.prodContinuousLinearEquiv 2 ℝ E F).toContinuousLinearMap

private theorem continuousOn_left_of_L2_pair {D : Set (Point n)} {u : Point n → E} {w : Point n → F}
    (h : ContinuousOn (fun p => WithLp.toLp 2 (u p, w p)) D) : ContinuousOn u D :=
  (fstL2 (E := E) (F := F)).continuous.comp_continuousOn h

private theorem continuousOn_right_of_L2_pair {D : Set (Point n)} {u : Point n → E} {w : Point n → F}
    (h : ContinuousOn (fun p => WithLp.toLp 2 (u p, w p)) D) : ContinuousOn w D :=
  (sndL2 (E := E) (F := F)).continuous.comp_continuousOn h

private theorem tangentialConvolve_diffQuot_pair [CompleteSpace E] [CompleteSpace F]
    (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K) (t : ℝ) (v : Vec n) {R I S : ℝ}
    (hconv : ℓ + R ≤ I) (hD : ‖t • v‖ + I ≤ S)
    {u : Point n → E} {w : Point n → F}
    (h : ContinuousOn (fun p => WithLp.toLp 2 (u p, w p)) (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    tangentialConvolve ℓ K (tangentialDiffQuot t v (fun q => WithLp.toLp 2 (u q, w q))) p =
      WithLp.toLp 2 (tangentialConvolve ℓ K (tangentialDiffQuot t v u) p,
        tangentialConvolve ℓ K (tangentialDiffQuot t v w) p) := by
  have hQ := contDiffOn_zero.mp (contDiffOn_tangentialDiffQuot t v hD (contDiffOn_zero.mpr h))
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E F).injective
  apply Prod.ext
  · change fstL2 (tangentialConvolve ℓ K (tangentialDiffQuot t v
      (fun q => WithLp.toLp 2 (u q, w q))) p) = _
    rw [tangentialConvolve_apply_clm ℓ K hK hconv fstL2 hQ hp]
    rfl
  · change sndL2 (tangentialConvolve ℓ K (tangentialDiffQuot t v
      (fun q => WithLp.toLp 2 (u q, w q))) p) = _
    rw [tangentialConvolve_apply_clm ℓ K hK hconv sndL2 hQ hp]
    rfl

private theorem tangentialConvolve_congr_at (ℓ : ℝ) (K : Vec n → ℝ) {R S : ℝ}
    (hfit : ℓ + R ≤ S) {u w : Point n → E} (h : EqOn u w (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    tangentialConvolve ℓ K u p = tangentialConvolve ℓ K w p := by
  unfold tangentialConvolve
  apply setIntegral_congr_fun measurableSet_closedBall
  intro a ha
  have hA : ‖a‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  have hF : ‖a‖ + 1 * R ≤ S := by
    rw [one_mul]
    exact (add_le_add hA (le_refl R)).trans hfit
  change K a • u (spineRescale a 1 p) = K a • w (spineRescale a 1 p)
  rw [h (mapsTo_spineRescale_cylinder a zero_lt_one hF hp)]

private theorem smoothDiffQuot_commutes_with_jet [CompleteSpace E]
    (ℓ : ℝ) (K : Vec n → ℝ) (t : ℝ) (v : Vec n) {R I S : ℝ}
    (hconv : ℓ + R ≤ I) (hD : ‖t • v‖ + I ≤ S) (J : (Point n → E) → Point n → F)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    (hC : ∀ {w : Point n → E}, ContDiffOn ℝ 2 w (cylinder n I) →
      EqOn (J (tangentialConvolve ℓ K w)) (tangentialConvolve ℓ K (J w)) (cylinder n R))
    (hQ : ∀ {p : Point n}, ContDiffAt ℝ 2 u p → ContDiffAt ℝ 2 u (spineRescale (t • v) 1 p) →
      J (tangentialDiffQuot t v u) p = tangentialDiffQuot t v (J u) p) :
    EqOn (J (tangentialConvolve ℓ K (tangentialDiffQuot t v u)))
      (tangentialConvolve ℓ K (tangentialDiffQuot t v (J u))) (cylinder n R) := by
  intro p hp
  rw [hC (contDiffOn_tangentialDiffQuot t v hD hu) hp]
  apply tangentialConvolve_congr_at ℓ K hconv _ hp
  intro x hx
  have hIS : I ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hD
  have hxs : x ∈ cylinder n S :=
    (prod_mono (Ioo_subset_Ioo le_rfl hIS) (Metric.ball_subset_ball hIS)) hx
  have hshift := mapsTo_spineRescale_cylinder (t • v) zero_lt_one
    (show ‖t • v‖ + 1 * I ≤ S by simpa only [one_mul] using hD) hx
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  exact hQ (hu.contDiffAt (hOpen.mem_nhds hxs)) (hu.contDiffAt (hOpen.mem_nhds hshift))

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 220000 in
/-- Each of the eight contributions to the mixed solution norm is controlled
by the same moved-kernel factor. In particular no value bound on the
translation coefficient is needed. -/
theorem cylMinimalXOn_tangentialConvolve_diffQuot_le
    (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (hα : 0 < α) (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : ContDiff ℝ 1 K) (hKs : ∀ a ∉ Metric.closedBall (0 : Vec n) ℓ, K a = 0)
    (t : ℝ) (v : Vec n) {R S : ℝ} (hfit : ℓ + ‖t • v‖ + R ≤ S)
    {zH : Point n → LinkSobolev A s} {z0 : Point n → Vec d}
    {z1 : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s}
    (hzH : ContDiffOn ℝ 2 zH (cylinder n S)) (hz0 : ContDiffOn ℝ 2 z0 (cylinder n S))
    (hz1 : ContDiffOn ℝ 2 z1 (cylinder n S))
    (hX : cylMinimalXOn A k α 1 (cylinder n S) zH z0 z1 U M H < ⊤) :
    cylMinimalXOn A k α 1 (cylinder n R)
      (tangentialConvolve ℓ K (tangentialDiffQuot t v zH))
      (tangentialConvolve ℓ K (tangentialDiffQuot t v z0))
      (tangentialConvolve ℓ K (tangentialDiffQuot t v z1))
      (tangentialConvolve ℓ K (tangentialDiffQuot t v U))
      (tangentialConvolve ℓ K (tangentialDiffQuot t v M))
      (tangentialConvolve ℓ K (tangentialDiffQuot t v H)) ≤
        (2 * ENNReal.ofReal (‖v‖ * ∫ a, ‖fderiv ℝ K a‖)) *
          cylMinimalXOn A k α 1 (cylinder n S) zH z0 z1 U M H := by
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  let : CompleteSpace (LinkTensorSobolev A 1 s) :=
    (isClosed_closure : IsClosed (linkTensorSobolevSubspace A 1 s : Set (LinkTensorJetL2 A 1 s))).completeSpace_coe
  let : CompleteSpace (LinkTensorSobolev A 2 s) :=
    (isClosed_closure : IsClosed (linkTensorSobolevSubspace A 2 s : Set (LinkTensorJetL2 A 2 s))).completeSpace_coe
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)) :=
    PiLp.normedSpace 2 ℝ (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)
  let _ : CompleteSpace (PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)) :=
    PiLp.completeSpace 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)
  let I := ℓ + R
  have hconv : ℓ + R ≤ I := le_rfl
  have hD : ‖t • v‖ + I ≤ S := by dsimp [I]; linarith
  let B := 2 * ENNReal.ofReal (‖v‖ * ∫ a, ‖fderiv ℝ K a‖)
  let smooth {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (w : Point n → V) :=
    tangentialConvolve ℓ K (tangentialDiffQuot t v w)
  have hMove {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {w w' : Point n → V} (h : cylHolder α S w < ⊤)
      (he : EqOn w' (smooth w) (cylinder n R)) : cylHolder α R w' ≤ B * cylHolder α S w := by
    rw [cylHolder_congr α R he]
    exact cylHolder_tangentialConvolve_diffQuot_le_cylHolder α hα ℓ K hK hKs t v hfit h
  simp only [cylMinimalXOn, cylScaledHolderOn_one_cylinder] at hX ⊢
  obtain ⟨hX, hJ1⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, hG1⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, h1⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, hJ0⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, hG0⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hX, hJH⟩ := ENNReal.add_lt_top.mp hX
  obtain ⟨hQ, hGH⟩ := ENNReal.add_lt_top.mp hX
  have hGrad {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {w : Point n → V} (hw : ContDiffOn ℝ 2 w (cylinder n S)) :
      EqOn (cylGradient (smooth w)) (smooth (cylGradient w)) (cylinder n R) :=
    smoothDiffQuot_commutes_with_jet ℓ K t v hconv hD cylGradient hw
      (fun h p hp => cylGradient_tangentialConvolve ℓ K hK.continuous hconv (h.of_le (by norm_num)) hp)
      (fun h h' => cylGradient_tangentialDiffQuot t v (h.of_le (by norm_num)) (h'.of_le (by norm_num)))
  have hHess {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
      {w : Point n → V} (hw : ContDiffOn ℝ 2 w (cylinder n S)) :
      EqOn (weightedHessian (smooth w)) (smooth (weightedHessian w)) (cylinder n R) :=
    smoothDiffQuot_commutes_with_jet ℓ K t v hconv hD weightedHessian hw
      (fun h p hp => weightedHessian_tangentialConvolve ℓ K hK.continuous hconv h hp)
      (weightedHessian_tangentialDiffQuot t v)
  have hGrad1 : EqOn (rCylGradient (smooth z1)) (smooth (rCylGradient z1)) (cylinder n R) :=
    smoothDiffQuot_commutes_with_jet ℓ K t v hconv hD rCylGradient hz1
      (fun h p hp => rCylGradient_tangentialConvolve ℓ K hK.continuous hconv (h.of_le (by norm_num)) hp)
      (fun h h' => rCylGradient_tangentialDiffQuot t v (h.of_le (by norm_num)) (h'.of_le (by norm_num)))
  have hHess1 : EqOn (rSqCylHessian (smooth z1)) (smooth (rSqCylHessian z1)) (cylinder n R) :=
    smoothDiffQuot_commutes_with_jet ℓ K t v hconv hD rSqCylHessian hz1
      (fun h p hp => rSqCylHessian_tangentialConvolve ℓ K hK.continuous hconv h hp)
      (rSqCylHessian_tangentialDiffQuot t v)
  have hMoveQ := hMove hQ (w' := fun p => p.1⁻¹ • smooth zH p) (by
    intro p hp
    change p.1⁻¹ • smooth zH p = smooth (fun x => x.1⁻¹ • zH x) p
    unfold smooth
    have he : tangentialDiffQuot t v (fun x => x.1⁻¹ • zH x) =
        fun x => x.1⁻¹ • tangentialDiffQuot t v zH x := by
      funext x
      exact tangentialDiffQuot_radial_smul t v Inv.inv zH x
    rw [he]
    exact (tangentialConvolve_radial_smul ℓ K Inv.inv (tangentialDiffQuot t v zH) p).symm)
  have hMoveGH := hMove hGH (w' := fun p => WithLp.toLp 2 (cylGradient (smooth zH) p, smooth U p)) (by
    intro p hp
    change WithLp.toLp 2 (cylGradient (smooth zH) p, smooth U p) =
      smooth (fun x => WithLp.toLp 2 (cylGradient zH x, U x)) p
    rw [hGrad hzH hp]
    exact (tangentialConvolve_diffQuot_pair ℓ K hK.continuous t v hconv hD
      (uniformContinuousOn_of_cylHolder hα hGH).continuousOn hp).symm)
  have hMoveJH := hMove hJH (w' := fun p => WithLp.toLp 2 (weightedHessian (smooth zH) p,
    WithLp.toLp 2 (smooth M p, WithLp.toLp 2 (smooth M p, smooth H p)))) (by
    intro p hp
    have hCont := (uniformContinuousOn_of_cylHolder hα hJH).continuousOn
    have hRight := continuousOn_right_of_L2_pair hCont
    have hInner := continuousOn_right_of_L2_pair hRight
    change WithLp.toLp 2 (weightedHessian (smooth zH) p,
      WithLp.toLp 2 (smooth M p, WithLp.toLp 2 (smooth M p, smooth H p))) =
        tangentialConvolve ℓ K (tangentialDiffQuot t v (fun x => WithLp.toLp 2 (weightedHessian zH x,
          WithLp.toLp 2 (M x, WithLp.toLp 2 (M x, H x))))) p
    rw [hHess hzH hp]
    rw [tangentialConvolve_diffQuot_pair ℓ K hK.continuous t v hconv hD hCont hp,
      tangentialConvolve_diffQuot_pair ℓ K hK.continuous t v hconv hD hRight hp,
      tangentialConvolve_diffQuot_pair ℓ K hK.continuous t v hconv hD hInner hp])
  simp only [mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hMoveQ hMoveGH) hMoveJH) (hMove hG0 (hGrad hz0))) (hMove hJ0 (hHess hz0)))
    (hMove h1 (fun _ _ => rfl))) (hMove hG1 hGrad1)) (hMove hJ1 hHess1)

end

end Schauder.Analyticity
