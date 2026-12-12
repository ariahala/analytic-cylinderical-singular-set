import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import TauCeti.Analysis.Holder.Bilinear

/-! # Analytic pointwise substitution on bounded Hölder fields

Lifting a Taylor coefficient to fields preserves its pointwise values and does
not increase its operator norm. The Taylor radius is therefore uniform in the
metric domain and the Hölder exponent.
-/

namespace Schauder.Analyticity

open Filter TauCeti
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

universe u v

variable (α : ℝ≥0) (X : Type v) [MetricSpace X]
variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_holderMultilinear (k : ℕ) (A : E [×k]→L[ℝ] F) :
    ∃ T : (HolderSpace α X E) [×k]→L[ℝ] (HolderSpace α X F),
      ‖T‖ ≤ ‖A‖ ∧ ∀ w x, T w x = A (fun i => w i x) := by
  induction k generalizing F with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℝ (HolderSpace α X E) (HolderSpace α X F)
    refine ⟨e.symm (HolderSpace.const (A 0)), ?_, ?_⟩
    · rw [e.symm.norm_map]
      exact (HolderSpace.norm_const_le _).trans_eq A.fin0_apply_norm
    · intro w x
      change HolderSpace.const (α := α) (A 0) x = _
      rw [HolderSpace.const_apply]
      exact congrArg A (Subsingleton.elim _ _)
  | succ k ih =>
    obtain ⟨T, hT, hval⟩ := ih A.curryRight
    let B := (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).compHolder₂ (α := α) (X := X)
    refine ⟨(B.compContinuousMultilinearMap T).uncurryRight, ?_, ?_⟩
    · rw [ContinuousMultilinearMap.uncurryRight_norm]
      have hB : ‖B‖ ≤ 1 := (ContinuousLinearMap.norm_compHolder₂_le _).trans
        (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E →L[ℝ] F))
      calc
        _ ≤ ‖B‖ * ‖T‖ := B.norm_compContinuousMultilinearMap_le T
        _ ≤ 1 * ‖T‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
        _ ≤ ‖A‖ := by simpa only [one_mul, ContinuousMultilinearMap.curryRight_norm] using hT
    · intro w x
      change B (T (Fin.init w)) (w (Fin.last k)) x = _
      simp only [B, ContinuousLinearMap.compHolder₂_apply, ContinuousLinearMap.id_apply, hval,
        ContinuousMultilinearMap.curryRight_apply]
      exact congrArg A (Fin.snoc_init_self (fun i => w i x))

/-- Pointwise lift of a multilinear coefficient to the bounded Hölder norm. -/
def holderSubstitutionCoeff {k : ℕ} (A : E [×k]→L[ℝ] F) :
    (HolderSpace α X E) [×k]→L[ℝ] (HolderSpace α X F) :=
  (exists_holderMultilinear α X k A).choose

theorem norm_holderSubstitutionCoeff_le {k : ℕ} (A : E [×k]→L[ℝ] F) :
    ‖holderSubstitutionCoeff α X A‖ ≤ ‖A‖ :=
  (exists_holderMultilinear α X k A).choose_spec.1

@[simp] theorem holderSubstitutionCoeff_apply {k : ℕ} (A : E [×k]→L[ℝ] F)
    (w : Fin k → HolderSpace α X E) (x : X) :
    holderSubstitutionCoeff α X A w x = A (fun i => w i x) :=
  (exists_holderMultilinear α X k A).choose_spec.2 w x

/-- Taylor coefficients of pointwise substitution. -/
def holderSubstitutionSeries (p : FormalMultilinearSeries ℝ E F) :
    FormalMultilinearSeries ℝ (HolderSpace α X E) (HolderSpace α X F) :=
  fun k => holderSubstitutionCoeff α X (p k)

theorem norm_holderSubstitutionSeries_le (p : FormalMultilinearSeries ℝ E F) (k : ℕ) :
    ‖holderSubstitutionSeries α X p k‖ ≤ ‖p k‖ := norm_holderSubstitutionCoeff_le α X _

theorem le_radius_holderSubstitutionSeries (p : FormalMultilinearSeries ℝ E F) :
    p.radius ≤ (holderSubstitutionSeries α X p).radius :=
  FormalMultilinearSeries.radius_le_of_le (norm_holderSubstitutionSeries_le α X p)

variable [CompleteSpace F] {f : E → F} {p : FormalMultilinearSeries ℝ E F} {r : ℝ≥0∞}

/-- The lifted Taylor series represents the substitution map throughout the
same ball as the original series. -/
theorem hasFPowerSeriesOnBall_holderSubstitution (hp : HasFPowerSeriesOnBall f p 0 r) :
    HasFPowerSeriesOnBall (holderSubstitutionSeries α X p).sum
      (holderSubstitutionSeries α X p) 0 r := by
  have hr := hp.r_le.trans (le_radius_holderSubstitutionSeries α X p)
  exact ((holderSubstitutionSeries α X p).hasFPowerSeriesOnBall
    (hp.r_pos.trans_le hr)).mono hp.r_pos hr

/-- At each interior point of the field ball the sum takes precisely the
physical pointwise value. -/
theorem holderSubstitution_sum_apply (hp : HasFPowerSeriesOnBall f p 0 r)
    {w : HolderSpace α X E} (hw : w ∈ Metric.eball 0 r) (x : X) :
    (holderSubstitutionSeries α X p).sum w x = f (w x) := by
  have hx : w x ∈ Metric.eball 0 r := by
    apply mem_eball_zero_iff.mpr
    exact lt_of_le_of_lt (eNorm_le_iff_norm_le.mpr (w.norm_apply_le x))
      (mem_eball_zero_iff.mp hw)
  have hs := (HolderSpace.evalCLM (α := α) (Y := F) x).hasSum
    ((hasFPowerSeriesOnBall_holderSubstitution α X hp).hasSum hw)
  have hs' : HasSum (fun k => p k (fun _ => w x)) ((holderSubstitutionSeries α X p).sum w x) := by
    simpa only [Function.comp_apply, HolderSpace.evalCLM_apply, holderSubstitutionSeries,
      holderSubstitutionCoeff_apply, zero_add] using hs
  exact hs'.unique (by simpa only [zero_add] using hp.hasSum hx)

/-- The pointwise lift of an analytic germ is analytic in the full field norm
on a ball independent of the exponent and the metric domain. -/
theorem analyticOnNhd_holderSubstitution (hp : HasFPowerSeriesOnBall f p 0 r) :
    AnalyticOnNhd ℝ (holderSubstitutionSeries α X p).sum (Metric.eball 0 r) :=
  (hasFPowerSeriesOnBall_holderSubstitution α X hp).analyticOnNhd

/-- Vanishing of the linear term survives lifting to Hölder fields. -/
theorem fderiv_holderSubstitution_zero (hp : HasFPowerSeriesOnBall f p 0 r)
    (hf : fderiv ℝ f 0 = 0) :
    fderiv ℝ (holderSubstitutionSeries α X p).sum 0 = 0 := by
  have hp₁ : p 1 = 0 := (continuousMultilinearCurryFin1 ℝ E F).injective (by
    rw [← hp.hasFPowerSeriesAt.fderiv_eq, hf, map_zero])
  have hl₁ : holderSubstitutionSeries α X p 1 = 0 := norm_le_zero_iff.mp
    ((norm_holderSubstitutionSeries_le α X p 1).trans_eq (by rw [hp₁, norm_zero]))
  rw [(hasFPowerSeriesOnBall_holderSubstitution α X hp).hasFPowerSeriesAt.fderiv_eq, hl₁, map_zero]

/-- Differentiating a Hölder substitution at an interior field and evaluating
at a spatial point gives the physical multilinear derivative at that point. -/
theorem iteratedFDeriv_holderSubstitution_apply (hp : HasFPowerSeriesOnBall f p 0 r)
    {w : HolderSpace α X E} (hw : w ∈ Metric.eball 0 r) (x : X) (k : ℕ)
    (u : Fin k → HolderSpace α X E) :
    (iteratedFDeriv ℝ k (holderSubstitutionSeries α X p).sum w u) x =
      iteratedFDeriv ℝ k f (w x) (fun i => u i x) := by
  let evE : HolderSpace α X E →L[ℝ] E := HolderSpace.evalCLM x
  let evF : HolderSpace α X F →L[ℝ] F := HolderSpace.evalCLM x
  let Φ := (holderSubstitutionSeries α X p).sum
  let s := Metric.eball (0 : E) r
  have hs : IsOpen s := Metric.isOpen_eball
  have hx : evE w ∈ s := mem_eball_zero_iff.mpr
    ((eNorm_le_iff_norm_le.mpr (w.norm_apply_le x)).trans_lt (mem_eball_zero_iff.mp hw))
  have hfs : ContDiffOn ℝ (k : ℕ) f s := fun z hz =>
    (hp.analyticAt_of_mem hz).contDiffAt.contDiffWithinAt
  have hΦ := (analyticOnNhd_holderSubstitution α X hp) w hw
  have hEq : evF ∘ Φ =ᶠ[𝓝 w] f ∘ evE := by
    filter_upwards [Metric.isOpen_eball.mem_nhds hw] with z hz
    exact holderSubstitution_sum_apply α X hp hz x
  have hDeriv := (hEq.iteratedFDeriv ℝ k).eq_of_nhds
  have hRight := evE.iteratedFDerivWithin_comp_right hfs hs.uniqueDiffOn
    (hs.preimage evE.continuous).uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen k (hs.preimage evE.continuous) hx,
    iteratedFDerivWithin_of_isOpen k hs hx] at hRight
  rw [evF.iteratedFDeriv_comp_left (hΦ.contDiffAt (n := (k : ℕ))) le_rfl, hRight] at hDeriv
  exact congrArg (fun M => M u) hDeriv

end
end Schauder.Analyticity
