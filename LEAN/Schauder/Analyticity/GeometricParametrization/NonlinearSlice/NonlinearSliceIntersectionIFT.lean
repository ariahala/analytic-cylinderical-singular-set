import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.MeanValue

/-! # A smooth implicit solve on a fixed ball -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff NNReal Topology

/-- Choose one positive tolerance within both the open invertibility
neighborhood and the inverse operator norm bound. -/
theorem exists_positive_intersectionOperatorTolerance
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [Nontrivial X]
    (L : X ≃L[ℝ] Y) :
    ∃ c : ℝ≥0, 0 < c ∧ c < ‖(L.symm : Y →L[ℝ] X)‖₊⁻¹ ∧
      ∀ D : X →L[ℝ] Y, ‖D - (L : X →L[ℝ] Y)‖ ≤ c → D.IsInvertible := by
  have hL : (L : X →L[ℝ] Y).IsInvertible := ⟨L, rfl⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hL.eventually_nhds
  let ρ₀ : ℝ≥0 := ⟨ρ, hρ.le⟩
  have hρ₀ : 0 < ρ₀ := hρ
  have hInv : 0 < ‖(L.symm : Y →L[ℝ] X)‖₊⁻¹ := inv_pos.mpr L.nnNorm_symm_pos
  let c := min (ρ₀ / 2) (‖(L.symm : Y →L[ℝ] X)‖₊⁻¹ / 2)
  have hc : c < ρ₀ := (min_le_left _ _).trans_lt (NNReal.half_lt_self hρ₀.ne')
  refine ⟨c, lt_min (half_pos hρ₀) (half_pos hInv),
    (min_le_right _ _).trans_lt (NNReal.half_lt_self hInv.ne'), ?_⟩
  intro D hD
  apply hball D
  rw [Metric.mem_ball, dist_eq_norm]
  exact hD.trans_lt (NNReal.coe_lt_coe.mpr hc)


variable {E X Y : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A fixed model inverse and bounds on the residual and its partial derivative
give one interior zero of the residual on each fiber. The solution is smooth
on the whole parameter set. -/
theorem exists_contDiff_implicitGraph_on_ball
    (F : E × X → Y) (L : X ≃L[ℝ] Y) (x₀ : X)
    {U : Set E} (hU : IsOpen U) {R : ℝ} (hR : 0 < R)
    {c : ℝ≥0} (hc : c < ‖(L.symm : Y →L[ℝ] X)‖₊⁻¹)
    (hinv : ∀ D : X →L[ℝ] Y, ‖D - (L : X →L[ℝ] Y)‖ ≤ c → D.IsInvertible)
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball x₀ R))
    (hDerivative : ∀ e ∈ U, ∀ x ∈ ball x₀ R,
      ‖(fderiv ℝ F (e, x)).comp (inr ℝ E X) - (L : X →L[ℝ] Y)‖ ≤ c)
    (hResidual : ∀ e ∈ U, ‖F (e, x₀)‖ ≤ (‖(L.symm : Y →L[ℝ] X)‖⁻¹ - c) * (R / 2)) :
    ∃ G : E → X, ContDiffOn ℝ ∞ G U ∧ ∀ e ∈ U,
      G e ∈ ball x₀ R ∧ F (e, G e) = 0 ∧
        ∀ x ∈ ball x₀ R, F (e, x) = 0 → x = G e := by
  let B := ball x₀ R
  let B' := closedBall x₀ (R / 2)
  have hB : IsOpen B := isOpen_ball
  have hUB : IsOpen (U ×ˢ B) := hU.prod hB
  have hB' : B' ⊆ B := closedBall_subset_ball (half_lt_self hR)
  have hSmooth (e : E) (he : e ∈ U) (x : X) (hx : x ∈ B) :
      ContDiffAt ℝ ∞ F (e, x) :=
    (hF (e, x) ⟨he, hx⟩).contDiffAt (hUB.mem_nhds ⟨he, hx⟩)
  have hApprox (e : E) (he : e ∈ U) :
      ApproximatesLinearOn (fun x => F (e, x)) (L : X →L[ℝ] Y) B c := by
    let f (x : X) := F (e, x)
    let g (x : X) := f x - L x
    have hg (x : X) (hx : x ∈ B) : HasFDerivAt g
        ((fderiv ℝ F (e, x)).comp (inr ℝ E X) - (L : X →L[ℝ] Y)) x :=
      (((hSmooth e he x hx).differentiableAt (by simp)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right e x)).sub
          ((L : X →L[ℝ] Y).hasFDerivAt)
    have hLip : LipschitzOnWith c g B := by
      apply (convex_ball x₀ R).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      · exact fun x hx => (hg x hx).differentiableAt
      · intro x hx
        rw [(hg x hx).fderiv]
        exact_mod_cast hDerivative e he x hx
    exact hLip.approximatesLinearOn
  have hRoot (e : E) (he : e ∈ U) : ∃ x ∈ B, F (e, x) = 0 := by
    have hzero : (0 : Y) ∈ closedBall (F (e, x₀))
        (((L.toNonlinearRightInverse.nnNorm : ℝ)⁻¹ - c) * (R / 2)) := by
      rw [mem_closedBall, dist_zero_left]
      exact hResidual e he
    obtain ⟨x, hx, hFx⟩ := (hApprox e he).surjOn_closedBall_of_nonlinearRightInverse
      L.toNonlinearRightInverse (half_pos hR).le hB' hzero
    exact ⟨x, hB' hx, hFx⟩
  classical
  choose x hmem hzero using hRoot
  let G (e : E) : X := if he : e ∈ U then x e he else x₀
  have hG (e : E) (he : e ∈ U) : G e ∈ B ∧ F (e, G e) = 0 := by
    simpa only [G, dite_eq_left he] using And.intro (hmem e he) (hzero e he)
  have hUnique (e : E) (he : e ∈ U) (z : X) (hz : z ∈ B) (hFz : F (e, z) = 0) :
      z = G e :=
    (hApprox e he).injOn (Or.inr hc) hz (hG e he).1 (hFz.trans (hG e he).2.symm)
  refine ⟨G, ?_, fun e he => ⟨(hG e he).1, (hG e he).2, hUnique e he⟩⟩
  intro e he
  have hFE := hSmooth e he (G e) (hG e he).1
  have hInvE := hinv _ (hDerivative e he (G e) (hG e he).1)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let J := hFE.implicitFunction hn hInvE
  have hJ : ContDiffAt ℝ ∞ J e := hFE.contDiffAt_implicitFunction hn hInvE
  have hJe : J e = G e := hFE.implicitFunction_apply_self hn hInvE
  have hJB : ∀ᶠ p in 𝓝 e, J p ∈ B := hJ.continuousAt.eventually_mem
    (hB.mem_nhds (hJe.symm ▸ (hG e he).1))
  have hJF : ∀ᶠ p in 𝓝 e, F (p, J p) = F (e, G e) :=
    hFE.eventually_apply_implicitFunction hn hInvE
  have hEq : G =ᶠ[𝓝 e] J := by
    filter_upwards [hU.mem_nhds he, hJB, hJF] with p hp hpB hpF
    exact (hUnique p hp (J p) hpB (hpF.trans (hG e he).2)).symm
  exact (hJ.congr_of_eventuallyEq hEq).contDiffWithinAt

/-- The implicit solve persists for a smooth perturbation with a small
center value and a small derivative in the solved variables. The parameter
neighborhood, the solution ball and both smallness thresholds are chosen
before the perturbation. -/
theorem exists_contDiff_implicitGraph_of_small_perturbation
    (F₀ : E × X → Y) (L : X ≃L[ℝ] Y) (e₀ : E) (x₀ : X)
    {W : Set (E × X)} (hW : IsOpen W) (hcenter : (e₀, x₀) ∈ W)
    (hF₀ : ContDiffOn ℝ ∞ F₀ W) (hzero : F₀ (e₀, x₀) = 0)
    (hmodel : (fderiv ℝ F₀ (e₀, x₀)).comp (inr ℝ E X) = (L : X →L[ℝ] Y))
    {c : ℝ≥0} (hcPos : 0 < c) (hc : c < ‖(L.symm : Y →L[ℝ] X)‖₊⁻¹)
    (hinv : ∀ D : X →L[ℝ] Y, ‖D - (L : X →L[ℝ] Y)‖ ≤ c → D.IsInvertible) :
    ∃ s R ε : ℝ, 0 < s ∧ 0 < R ∧ 0 < ε ∧ ball e₀ s ×ˢ ball x₀ R ⊆ W ∧
      ∀ H : E × X → Y, ContDiffOn ℝ ∞ H (ball e₀ s ×ˢ ball x₀ R) →
        (∀ e ∈ ball e₀ s, ‖H (e, x₀)‖ ≤ ε) →
        (∀ e ∈ ball e₀ s, ∀ x ∈ ball x₀ R,
          ‖(fderiv ℝ H (e, x)).comp (inr ℝ E X)‖ ≤ ε) →
        ∃ g : E → X, ContDiffOn ℝ ∞ g (ball e₀ s) ∧ ∀ e ∈ ball e₀ s,
          g e ∈ ball x₀ R ∧ F₀ (e, g e) + H (e, g e) = 0 ∧
          ∀ x ∈ ball x₀ R, F₀ (e, x) + H (e, x) = 0 → x = g e := by
  let D (z : E × X) := (fderiv ℝ F₀ z).comp (inr ℝ E X)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hcPos
  have hcInv : (c : ℝ) < ‖(L.symm : Y →L[ℝ] X)‖⁻¹ := by exact_mod_cast hc
  have hF₀at := (hF₀ (e₀, x₀) hcenter).contDiffAt (hW.mem_nhds hcenter)
  have hD : ContinuousAt D (e₀, x₀) :=
    (hF₀at.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have hDN : ContinuousAt (fun z => ‖D z - (L : X →L[ℝ] Y)‖) (e₀, x₀) :=
    (hD.sub continuousAt_const).norm
  have hDNear : {z | ‖D z - (L : X →L[ℝ] Y)‖ < (c : ℝ) / 2} ∈ 𝓝 (e₀, x₀) :=
    hDN.tendsto.eventually_lt_const (by simpa only [D, hmodel, sub_self, norm_zero] using half_pos hc')
  have hBox : W ∩ {z | ‖D z - (L : X →L[ℝ] Y)‖ < (c : ℝ) / 2} ∈ 𝓝 (e₀, x₀) :=
    inter_mem (hW.mem_nhds hcenter) hDNear
  rw [nhds_prod_eq] at hBox
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hBox
  obtain ⟨R, hR, hRV⟩ := Metric.mem_nhds_iff.mp hV
  let τ : ℝ := (‖(L.symm : Y →L[ℝ] X)‖⁻¹ - c) * (R / 2)
  have hτ : 0 < τ := mul_pos (sub_pos.mpr hcInv) (half_pos hR)
  have hBaseIncl : ContinuousAt (fun e : E => (e, x₀)) e₀ :=
    continuousAt_id.prodMk continuousAt_const
  have hBase : ContinuousAt (fun e => ‖F₀ (e, x₀)‖) e₀ :=
    (hF₀at.continuousAt.comp_of_eq hBaseIncl rfl).norm
  have hBaseNear : {e | ‖F₀ (e, x₀)‖ < τ / 2} ∈ 𝓝 e₀ :=
    hBase.tendsto.eventually_lt_const (by simpa only [hzero, norm_zero] using half_pos hτ)
  obtain ⟨s, hs, hsU⟩ := Metric.mem_nhds_iff.mp (inter_mem hU hBaseNear)
  have hIn (e : E) (he : e ∈ ball e₀ s) (x : X) (hx : x ∈ ball x₀ R) :
      (e, x) ∈ W ∩ {z | ‖D z - (L : X →L[ℝ] Y)‖ < (c : ℝ) / 2} :=
    hUV ⟨(hsU he).1, hRV hx⟩
  let ε := min ((c : ℝ) / 2) (τ / 2)
  have hε : 0 < ε := lt_min (half_pos hc') (half_pos hτ)
  have hSub : ball e₀ s ×ˢ ball x₀ R ⊆ W := fun z hz => (hIn z.1 hz.1 z.2 hz.2).1
  refine ⟨s, R, ε, hs, hR, hε, hSub, ?_⟩
  intro H hH hH₀ hHD
  let F : E × X → Y := fun z => F₀ z + H z
  have hF : ContDiffOn ℝ ∞ F (ball e₀ s ×ˢ ball x₀ R) := (hF₀.mono hSub).add hH
  refine exists_contDiff_implicitGraph_on_ball F L x₀ isOpen_ball hR hc hinv hF ?_ ?_
  · intro e he x hx
    have hWz := (hIn e he x hx).1
    have hFderiv : HasFDerivAt F (fderiv ℝ F₀ (e, x) + fderiv ℝ H (e, x)) (e, x) :=
      (((hF₀ (e, x) hWz).contDiffAt (hW.mem_nhds hWz)).differentiableAt (by simp)).hasFDerivAt.add
        (((hH (e, x) ⟨he, hx⟩).contDiffAt
          ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨he, hx⟩)).differentiableAt (by simp)).hasFDerivAt
    rw [hFderiv.fderiv, ContinuousLinearMap.add_comp]
    change ‖D (e, x) + (fderiv ℝ H (e, x)).comp (inr ℝ E X) - (L : X →L[ℝ] Y)‖ ≤ c
    rw [add_sub_right_comm]
    refine (norm_add_le _ _).trans ?_
    have hOsc : ‖D (e, x) - (L : X →L[ℝ] Y)‖ ≤ (c : ℝ) / 2 := (hIn e he x hx).2.le
    have hPert := (hHD e he x hx).trans (min_le_left ((c : ℝ) / 2) (τ / 2))
    linarith only [hOsc, hPert]
  · intro e he
    change ‖F₀ (e, x₀) + H (e, x₀)‖ ≤ τ
    refine (norm_add_le _ _).trans ?_
    have hBaseSmall : ‖F₀ (e, x₀)‖ ≤ τ / 2 := (hsU he).2.le
    have hPert := (hH₀ e he).trans (min_le_right ((c : ℝ) / 2) (τ / 2))
    linarith only [hBaseSmall, hPert]

/-- A small smooth perturbation on the horizontal chart can be pulled back
through a fixed linear map of the slice parameters and the solved variables.
The horizontal $C^1$ threshold is chosen before the perturbation. -/
theorem exists_contDiff_implicitGraph_of_small_pulledBack_perturbation
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial X]
    (F₀ : E × X → Y) (L : X ≃L[ℝ] Y) (lift : E × X →L[ℝ] Z) (e₀ : E) (x₀ : X)
    {W : Set (E × X)} (hW : IsOpen W) (hcenter : (e₀, x₀) ∈ W)
    (hF₀ : ContDiffOn ℝ ∞ F₀ W) (hzero : F₀ (e₀, x₀) = 0)
    (hmodel : (fderiv ℝ F₀ (e₀, x₀)).comp (inr ℝ E X) = (L : X →L[ℝ] Y))
    {G : Set Z} (hG : IsOpen G) (hLift : MapsTo lift W G) :
    ∃ s R ε : ℝ, 0 < s ∧ 0 < R ∧ 0 < ε ∧ ball e₀ s ×ˢ ball x₀ R ⊆ W ∧
      ∀ u : Z → Y, ContDiffOn ℝ ∞ u G →
        (∀ w ∈ G, ‖u w‖ ≤ ε) → (∀ w ∈ G, ‖fderiv ℝ u w‖ ≤ ε) →
        ∃ g : E → X, ContDiffOn ℝ ∞ g (ball e₀ s) ∧ ∀ e ∈ ball e₀ s,
          g e ∈ ball x₀ R ∧ F₀ (e, g e) + u (lift (e, g e)) = 0 ∧
          ∀ x ∈ ball x₀ R, F₀ (e, x) + u (lift (e, x)) = 0 → x = g e := by
  obtain ⟨c, hcPos, hc, hInv⟩ := exists_positive_intersectionOperatorTolerance L
  obtain ⟨s, R, δ, hs, hR, hδ, hSub, hSolve⟩ :=
    exists_contDiff_implicitGraph_of_small_perturbation F₀ L e₀ x₀ hW hcenter
      hF₀ hzero hmodel hcPos hc hInv
  let D := lift.comp (inr ℝ E X)
  let K : ℝ := ‖D‖ + 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_left (norm_nonneg D))
  let ε := min δ (δ / K)
  have hε : 0 < ε := lt_min hδ (div_pos hδ hK)
  refine ⟨s, R, ε, hs, hR, hε, hSub, ?_⟩
  intro u hu hu₀ huD
  let H : E × X → Y := u ∘ lift
  have hEval (w : E × X) (hw : w ∈ ball e₀ s ×ˢ ball x₀ R) : lift w ∈ G :=
    hLift (hSub hw)
  have hH : ContDiffOn ℝ ∞ H (ball e₀ s ×ˢ ball x₀ R) :=
    hu.comp lift.contDiff.contDiffOn hEval
  have hH₀ (e : E) (he : e ∈ ball e₀ s) : ‖H (e, x₀)‖ ≤ δ := by
    change ‖u (lift (e, x₀))‖ ≤ δ
    exact (hu₀ _ (hEval _ ⟨he, mem_ball_self hR⟩)).trans (min_le_left δ (δ / K))
  have hHD (e : E) (he : e ∈ ball e₀ s) (x : X) (hx : x ∈ ball x₀ R) :
      ‖(fderiv ℝ H (e, x)).comp (inr ℝ E X)‖ ≤ δ := by
    have hw := hEval (e, x) ⟨he, hx⟩
    have hDeriv : HasFDerivAt H ((fderiv ℝ u (lift (e, x))).comp lift) (e, x) :=
      (((hu _ hw).contDiffAt (hG.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt.comp
        (e, x) lift.hasFDerivAt
    rw [hDeriv.fderiv, ContinuousLinearMap.comp_assoc]
    calc
      ‖(fderiv ℝ u (lift (e, x))).comp D‖ ≤ ‖fderiv ℝ u (lift (e, x))‖ * ‖D‖ :=
        opNorm_comp_le _ _
      _ ≤ (δ / K) * K :=
        mul_le_mul ((huD _ hw).trans (min_le_right δ (δ / K)))
          (le_add_of_nonneg_right zero_le_one) (norm_nonneg D) (div_nonneg hδ.le hK.le)
      _ = δ := div_mul_cancel₀ _ hK.ne'
  exact hSolve H hH hH₀ hHD

/-- The pulled-back implicit solve can be restricted to a box where the
entire derivative of the perturbed residual stays within a prescribed
tolerance of the derivative at the model center. This controls the
parameter and unknown derivatives at the same solved point. -/
theorem exists_contDiff_implicitGraph_of_small_pulledBack_perturbation_with_fderiv_close
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [Nontrivial X]
    (F₀ : E × X → Y) (L : X ≃L[ℝ] Y) (lift : E × X →L[ℝ] Z) (e₀ : E) (x₀ : X)
    {W : Set (E × X)} (hW : IsOpen W) (hcenter : (e₀, x₀) ∈ W)
    (hF₀ : ContDiffOn ℝ ∞ F₀ W) (hzero : F₀ (e₀, x₀) = 0)
    (hmodel : (fderiv ℝ F₀ (e₀, x₀)).comp (inr ℝ E X) = (L : X →L[ℝ] Y))
    {G : Set Z} (hG : IsOpen G) (hLift : MapsTo lift W G) {κ : ℝ} (hκ : 0 < κ) :
    ∃ s R ε : ℝ, 0 < s ∧ 0 < R ∧ 0 < ε ∧ ball e₀ s ×ˢ ball x₀ R ⊆ W ∧
      ∀ u : Z → Y, ContDiffOn ℝ ∞ u G →
        (∀ w ∈ G, ‖u w‖ ≤ ε) → (∀ w ∈ G, ‖fderiv ℝ u w‖ ≤ ε) →
        let F := fun w => F₀ w + u (lift w)
        (∀ w ∈ ball e₀ s ×ˢ ball x₀ R,
          ContDiffAt ℝ ∞ F w ∧ ‖fderiv ℝ F w - fderiv ℝ F₀ (e₀, x₀)‖ ≤ κ) ∧
        ∃ g : E → X, ContDiffOn ℝ ∞ g (ball e₀ s) ∧ ∀ e ∈ ball e₀ s,
          g e ∈ ball x₀ R ∧ F (e, g e) = 0 ∧
          ∀ x ∈ ball x₀ R, F (e, x) = 0 → x = g e := by
  have hD : ContinuousAt (fderiv ℝ F₀) (e₀, x₀) :=
    ((hF₀ _ hcenter).contDiffAt (hW.mem_nhds hcenter)).continuousAt_fderiv (by simp)
  have hNorm : ContinuousAt (fun w => ‖fderiv ℝ F₀ w - fderiv ℝ F₀ (e₀, x₀)‖) (e₀, x₀) :=
    (hD.sub continuousAt_const).norm
  have hNear : {w | ‖fderiv ℝ F₀ w - fderiv ℝ F₀ (e₀, x₀)‖ < κ / 2} ∈ 𝓝 (e₀, x₀) :=
    hNorm.tendsto.eventually_lt_const (by simpa only [sub_self, norm_zero] using half_pos hκ)
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp (inter_mem (hW.mem_nhds hcenter) hNear)
  have hBW : ball (e₀, x₀) r ⊆ W := fun w hw => (hB hw).1
  obtain ⟨s, R, δ, hs, hR, hδ, hSub, hSolve⟩ :=
    exists_contDiff_implicitGraph_of_small_pulledBack_perturbation F₀ L lift e₀ x₀
      isOpen_ball (mem_ball_self hr) (hF₀.mono hBW) hzero hmodel hG (fun _ hw => hLift (hBW hw))
  let K := ‖lift‖ + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (norm_nonneg lift) one_pos
  let ε := min δ (κ / 2 / K)
  have hεδ : ε ≤ δ := min_le_left _ _
  refine ⟨s, R, ε, hs, hR, lt_min hδ (div_pos (half_pos hκ) hK), hSub.trans hBW, ?_⟩
  intro u hu hu₀ huD
  refine ⟨?_, hSolve u hu (fun w hw => (hu₀ w hw).trans hεδ)
    (fun w hw => (huD w hw).trans hεδ)⟩
  intro w hw
  have hwW := hBW (hSub hw)
  have hwG := hLift hwW
  have hF := (hF₀ w hwW).contDiffAt (hW.mem_nhds hwW)
  have hU := (hu _ hwG).contDiffAt (hG.mem_nhds hwG)
  have hUD := hU.comp w lift.contDiff.contDiffAt
  have hDeriv := (hF.differentiableAt (by simp)).hasFDerivAt.add
    ((hU.differentiableAt (by simp)).hasFDerivAt.comp w lift.hasFDerivAt)
  refine ⟨hF.add hUD, ?_⟩
  change ‖fderiv ℝ (F₀ + u ∘ lift) w - fderiv ℝ F₀ (e₀, x₀)‖ ≤ κ
  rw [hDeriv.fderiv, add_sub_right_comm]
  have hErr : ‖(fderiv ℝ u (lift w)).comp lift‖ ≤ κ / 2 := by
    calc
      _ ≤ ‖fderiv ℝ u (lift w)‖ * ‖lift‖ := opNorm_comp_le _ _
      _ ≤ (κ / 2 / K) * K :=
        mul_le_mul ((huD _ hwG).trans (min_le_right _ _)) (le_add_of_nonneg_right zero_le_one)
          (norm_nonneg lift) (div_nonneg (half_pos hκ).le hK.le)
      _ = κ / 2 := div_mul_cancel₀ _ hK.ne'
  exact (norm_add_le _ _).trans ((add_le_add (hB (hSub hw)).2.le hErr).trans_eq (add_halves _))

end Schauder.Analyticity
