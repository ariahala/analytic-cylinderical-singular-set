import Schauder.Geometry.Link.Spectral.LinkExceptionalLocalRellich
import Schauder.Geometry.Link.Charts.LinkCompactChartCover
import Schauder.Geometry.Link.Charts.LinkCompactChartDensity
import Schauder.Geometry.Link.Sobolev.LinkChartFrameEnergy
import TauCeti.Analysis.Normed.Operator.Compact.Pi
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! Rellich compactness for the first-order angular Sobolev space. -/

namespace Schauder

open MeasureTheory Set Metric TopologicalSpace
open scoped ENNReal InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem linkFrameJet_zero_value (x : Vec l → Γ) (u : NormalSection Γ)
    (a : Fin 0 → Fin d) (p : Vec l) :
    linkFrameJet x u 0 a p = (u (x p)).val := by
  simp [linkFrameJet, linkChartJet]

private theorem chartValueEnergy_le (A : LinkAtlas l Γ) (i : Fin A.count)
    (u : SmoothNormalSection A) {x : Vec l} {r M : ℝ}
    {v : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict (ball x r))}
    (hrep : v =ᵐ[(volume : Measure (Vec l)).restrict (ball x r)] fun p => (u.val (A.param i p)).val)
    (hM : 0 ≤ M) (hbound : ∀ p ∈ ball x r,
      Real.sqrt (linkChartMetric (A.param i) p).det ≤ M) :
    (∫⁻ p in ball x r, ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
      ‖(u.val (A.param i p)).val‖ ^ 2) ∂(volume : Measure (Vec l))) ≤
      ENNReal.ofReal (M * ‖v‖ ^ 2) := by
  have hnorm : Integrable (fun p => ‖v p‖ ^ 2)
      ((volume : Measure (Vec l)).restrict (ball x r)) := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) v v
  calc
    _ ≤ ∫⁻ p in ball x r, ENNReal.ofReal (M * ‖v p‖ ^ 2) ∂(volume : Measure (Vec l)) := by
      apply lintegral_mono_ae
      filter_upwards [hrep, ae_restrict_mem (μ := (volume : Measure (Vec l)))
        isOpen_ball.measurableSet] with p h hp
      rw [← h]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hbound p hp) (sq_nonneg _))
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hnorm.const_mul M)
        (Filter.Eventually.of_forall fun _ => mul_nonneg hM (sq_nonneg _)),
        integral_const_mul, Lp.integral_norm_sq_eq_norm_sq]

private theorem exists_chartValueCLM_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (V : Opens (Vec l)) (hVc : IsCompact (closure (V : Set (Vec l))))
    (hV : closure (V : Set (Vec l)) ⊆ (A.param i).source) :
    ∃ P : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict V),
      ∀ u : SmoothNormalSection A,
        P (smoothLinkSobolev A hsphere 0 u) =ᵐ[(volume : Measure (Vec l)).restrict V]
          fun p => (u.val (A.param i p)).val := by
  let μ : Measure (Vec l) := volume
  let K := closure (V : Set (Vec l))
  have hsub : μ.restrict V ≤ μ.restrict K :=
    Measure.restrict_mono_set μ subset_closure
  let R : Lp (Vec d) 2 (μ.restrict K) →L[ℝ] Lp (Vec d) 2 (μ.restrict V) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using hsub)
  obtain ⟨P, hP⟩ := A.exists_fullChartCoordinateJetCLM hsphere (Nat.zero_le 0)
    i Fin.elim0 K hVc hV
  refine ⟨R.comp P, fun u => ?_⟩
  let v := smoothLinkSobolev A hsphere 0 u
  have h := hP v u (ae_smoothLinkSobolev A hsphere u)
  change P v =ᵐ[μ.restrict K] fun p => (u.val (A.param i p)).val at h
  change R (P v) =ᵐ[μ.restrict V] fun p => (u.val (A.param i p)).val
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans (ae_mono hsub h)

private theorem exists_norm_le_chartValueCLM (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {q : ℕ} (i : Fin q → Fin A.count) (x : Fin q → Vec l) (r : Fin q → ℝ)
    (hV : ∀ b, closure (ball (x b) (r b)) ⊆ (A.param (i b)).source)
    (hcover : ∀ θ : Γ, ∃ b, θ ∈ A.param (i b) '' ball (x b) (r b))
    (S : LinkSobolev A 0 →L[ℝ]
      (∀ b, Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict (ball (x b) (r b)))))
    (hS : ∀ (u : SmoothNormalSection A) (b : Fin q),
      S (smoothLinkSobolev A hsphere 0 u) b =ᵐ[(volume : Measure (Vec l)).restrict (ball (x b) (r b))]
        fun p => (u.val (A.param (i b) p)).val) :
    ∃ C : ℝ, ∀ v : LinkSobolev A 0, ‖v‖ ≤ C * ‖S v‖ := by
  classical
  have hVc (b : Fin q) : IsCompact (closure (ball (x b) (r b))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  choose m C hm hC hbound using fun b : Fin q =>
    A.exists_chartDensity_bounds_on_compact (i b) (hVc b) (hV b)
  let C₀ : ℝ := ∑ b : Fin q, C b
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun b _ => (hC b).le
  refine ⟨Real.sqrt C₀, ?_⟩
  intro v
  refine (denseRange_smoothLinkSobolev A hsphere 0).induction_on v
    (isClosed_le continuous_norm (continuous_const.mul S.continuous.norm)) ?_
  intro u
  let w := smoothLinkSobolev A hsphere 0 u
  change ‖w‖ ≤ Real.sqrt C₀ * ‖S w‖
  have hjet := A.ofReal_norm_sq_smoothLinkJet_le_sum_chart_ball_energies (s := 0) hsphere u w.val
    (ae_smoothLinkSobolev A hsphere u) i x r (fun b => subset_closure.trans (hV b)) hcover
  have hterm (b : Fin q) :
      (∑ j : Fin 1, ∑ a : Fin j.val → Fin d,
        ∫⁻ p in ball (x b) (r b),
          ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param (i b)) p).det *
            ‖linkFrameJet (A.param (i b)) u.val j.val a p‖ ^ 2)
          ∂(volume : Measure (Vec l))) ≤ ENNReal.ofReal (C b * ‖S w b‖ ^ 2) := by
    rw [Fin.sum_univ_one]
    change (∑ a : Fin 0 → Fin d,
      ∫⁻ p in ball (x b) (r b),
        ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param (i b)) p).det *
          ‖linkFrameJet (A.param (i b)) u.val 0 a p‖ ^ 2)
        ∂(volume : Measure (Vec l))) ≤ _
    rw [Fintype.sum_unique]
    simp only [linkFrameJet_zero_value]
    exact chartValueEnergy_le A (i b) u (hS u b) (hC b).le
      (fun p hp => (hbound b p (subset_closure hp)).2)
  have hsq : ENNReal.ofReal (‖w‖ ^ 2) ≤ ENNReal.ofReal (C₀ * ‖S w‖ ^ 2) := by
    refine hjet.trans ((Finset.sum_le_sum fun b _ => hterm b).trans ?_)
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
      (fun b _ => mul_nonneg (hC b).le (sq_nonneg _))]
    exact Finset.sum_le_sum fun b _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_le_pi_norm (S w) b))
        (hC b).le)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hC₀]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₀ (sq_nonneg _))).mp hsq

/-- Forgetting the first angular derivatives is a compact map into angular (L²). -/
theorem LinkAtlas.isCompactOperator_lowerLinkSobolevCLM_one_zero
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    IsCompactOperator (lowerLinkSobolevCLM A (Nat.zero_le 1)) := by
  classical
  obtain ⟨q, i, x, r, hr, hcover⟩ :=
    A.exists_finite_precompact_chart_ball_cover (M := 2) (by norm_num)
  let V (b : Fin q) : Opens (Vec l) := ⟨ball (x b) (r b), isOpen_ball⟩
  let U (b : Fin q) : Opens (Vec l) := ⟨ball (x b) (2 * r b), isOpen_ball⟩
  have hVU (b : Fin q) : closure (V b : Set (Vec l)) ⊆ (U b : Set (Vec l)) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith [(hr b).1]))
  have hUs (b : Fin q) : closure (U b : Set (Vec l)) ⊆ (A.param (i b)).source :=
    closure_ball_subset_closedBall.trans (hr b).2
  have hUc (b : Fin q) : IsCompact (closure (U b : Set (Vec l))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hVc (b : Fin q) : IsCompact (closure (V b : Set (Vec l))) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  choose T hTc hT using fun b =>
    A.exists_compact_chartValueCLM hsphere (i b) (U b) (V b) (hUc b) (hUs b) (hVU b)
  let μ : Measure (Vec l) := volume
  let W (b : Fin q) := Lp (Vec d) 2 (μ.restrict (V b))
  have hVs (b : Fin q) : closure (V b : Set (Vec l)) ⊆ (A.param (i b)).source :=
    (hVU b).trans (subset_closure.trans (hUs b))
  choose P hP using fun b : Fin q =>
    exists_chartValueCLM_zero A hsphere (i b) (V b) (hVc b) (hVs b)
  let S : LinkSobolev A 0 →L[ℝ] (∀ b, W b) := ContinuousLinearMap.pi P
  let M : LinkSobolev A 1 →L[ℝ] (∀ b, W b) := ContinuousLinearMap.pi T
  have hMc : IsCompactOperator M := IsCompactOperator.pi hTc
  let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
  have hfac : ∀ v, S (L v) = M v := by
    intro v
    refine (denseRange_smoothLinkSobolev A hsphere 1).induction_on v
      (isClosed_eq (S.continuous.comp L.continuous) M.continuous) ?_
    intro u
    rw [show L (smoothLinkSobolev A hsphere 1 u) = smoothLinkSobolev A hsphere 0 u
      from lowerLinkSobolevCLM_smoothLinkSobolev A hsphere (Nat.zero_le 1) u]
    funext b
    have hTb : T b (smoothLinkSobolev A hsphere 1 u) =ᵐ[μ.restrict (V b)]
        fun p => (u.val (A.param (i b) p)).val := hT b u
    exact Lp.ext ((hP b u).trans hTb.symm)
  obtain ⟨C, hnorm⟩ := exists_norm_le_chartValueCLM A hsphere i x r hVs hcover S
    (fun u b => hP b u)
  obtain ⟨K, hK⟩ := (antilipschitzWith_iff_exists_mul_le_norm (f := S)).mpr
    ⟨(|C| + 1)⁻¹, inv_pos.mpr (by positivity), fun v =>
      (inv_mul_le_iff₀ (by positivity : 0 < |C| + 1)).mpr
        ((hnorm v).trans (mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (norm_nonneg _)))⟩
  let _ : CompleteSpace (LinkSobolev A 0) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).completeSpace_coe
  have hEmb := hK.isClosedEmbedding S.uniformContinuous
  obtain ⟨Z, hZ, hpre⟩ := hMc
  refine ⟨S ⁻¹' Z, hEmb.isCompact_preimage hZ, ?_⟩
  change L ⁻¹' (S ⁻¹' Z) ∈ nhds 0
  rw [Set.preimage_preimage, show (fun v => S (L v)) = ⇑M from funext hfac]
  exact hpre

end Schauder
