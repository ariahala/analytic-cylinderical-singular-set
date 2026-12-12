import Schauder.Geometry.Link.Sobolev.LinkSphericalSmoothJetsSpan
import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport
import Schauder.Geometry.Link.Sobolev.LinkAllOrderFrameJetChartSourceL2
import Schauder.Geometry.Link.Jets.LinkSphericalLocalFirstDerivativeRecovery
import Schauder.Geometry.Link.Jets.LinkFirstFrameJetAmbientDerivativeUpperBound
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

import Schauder.Geometry.Link.Sobolev.LinkLocalWeakDerivativeLimit
import Schauder.Geometry.Link.Sobolev.LinkFullCompactFirstDerivativeL2
import Schauder.Geometry.Link.Sobolev.LinkFullChartCoordinateJetCLM

namespace Schauder

open Filter MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

private theorem firstJet_norm_toLp_le {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : MemLp f 2 μ) (c : ℝ≥0) (r : ℝ) (hr : 0 ≤ r)
    (h : eLpNorm f 2 μ ≤ (c : ℝ≥0∞) * ENNReal.ofReal r) :
    ‖hf.toLp f‖ ≤ (c : ℝ) * r := by
  rw [Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp]
  have hfin := ENNReal.mul_ne_top (a := (c : ℝ≥0∞))
    (b := ENNReal.ofReal r) ENNReal.coe_ne_top ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hr]
    using ENNReal.toReal_mono hfin h

private theorem firstJet_lp_norm_le_of_ae {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure α} (f : Lp E 2 μ) (g : Lp F 2 μ) (c : ℝ≥0)
    (h : ∀ᵐ p ∂μ, ‖f p‖ ≤ (c : ℝ) * ‖g p‖) :
    ‖f‖ ≤ (c : ℝ) * ‖g‖ := by
  let b : α → F := (c : ℝ) • (g : α → F)
  have hf : AEStronglyMeasurable (f : α → E) μ := Lp.aestronglyMeasurable f
  have hb : AEStronglyMeasurable b μ := (Lp.aestronglyMeasurable g).const_smul (c : ℝ)
  have hm : ∀ᵐ p ∂μ, ‖f p‖ ≤ ‖b p‖ := by
    filter_upwards [h] with p hp
    simpa only [b, Pi.smul_apply, norm_smul, Real.norm_of_nonneg c.coe_nonneg] using hp
  have hmₑ : ∀ᵐ p ∂μ, ‖f p‖ₑ ≤ ‖b p‖ₑ := by
    filter_upwards [hm] with p hp
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hp
  have hle : eLpNorm (f : α → E) 2 μ ≤ eLpNorm b 2 μ := by
    apply eLpNorm_mono_ae <;> first
    | exact hf
    | exact hb
    | exact hm
    | exact hmₑ
  have hscale : eLpNorm b 2 μ ≤ (c : ℝ≥0∞) * eLpNorm (g : α → F) 2 μ := by
    have hc : ‖(c : ℝ)‖ₑ = (c : ℝ≥0∞) := by
      rw [← ofReal_norm, Real.norm_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [← hc]
    change eLpNorm ((c : ℝ) • (g : α → F)) 2 μ ≤ _
    first
    | exact eLpNorm_const_smul_le (c : ℝ) (g : α → F)
    | exact eLpNorm_const_smul_le (c := (c : ℝ))
    | exact (eLpNorm_const_smul (c : ℝ) (g : α → F)).le
  have hg : eLpNorm (g : α → F) 2 μ < ⊤ := Lp.memLp g
  have hfin : (c : ℝ≥0∞) * eLpNorm (g : α → F) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top hg.ne
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.coe_toReal] using
    ENNReal.toReal_mono hfin (hle.trans hscale)

private theorem firstJet_rep_sub {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u v : SmoothNormalSection A) (x y : LinkJetL2 A s)
    (hu : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (x t) p = weightedJetComponent A u t p)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (y t) p = weightedJetComponent A v t p) :
    ∃ w : SmoothNormalSection A,
      (∀ θ : Γ, (w.val θ).val = (u.val θ).val - (v.val θ).val) ∧
      (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        ((x - y) t) p = weightedJetComponent A w t p) := by
  let w : SmoothNormalSection A := by
    refine ⟨fun θ => u.val θ - v.val θ, ?_⟩
    intro i m
    exact (u.property i m).sub (v.property i m)
  refine ⟨w, fun _ => rfl, ?_⟩
  intro t
  rw [PiLp.sub_apply]
  filter_upwards [Lp.coeFn_sub (x t) (y t), hu t, hv t] with p hsub hx hy
  simp only [Pi.sub_apply] at hsub
  rw [hsub, hx, hy]
  have hw (θ : Γ) : w.val θ = (1 : ℝ) • u.val θ + (-1 : ℝ) • v.val θ := by
    simp only [w, one_smul, neg_smul, sub_eq_add_neg]
  simpa only [one_smul, neg_smul, sub_eq_add_neg] using
    (weightedJetComponent_linear_combination A hsphere u v w 1 (-1) hw t p).symm

private theorem firstJet_compact_weight_bound {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ b : ℝ≥0, ∀ p ∈ K,
      |Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)| ≤ (b : ℝ) := by
  let x := A.param i
  have hvec (a : Fin l) : ContinuousOn (linkChartVector x a) K := by
    intro p hp
    have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
      ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds (hKi hp))).fderiv_right
        (by norm_num)
    exact (hD.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have hg : ContinuousOn (linkChartMetric x) K := by
    exact continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
      (hvec a).inner (hvec b)
  have hdet : Continuous (fun M : Matrix (Fin l) (Fin l) ℝ => M.det) := by
    classical
    simp only [Matrix.det_apply]
    fun_prop
  have hw : ContinuousOn
      (fun p => |Real.sqrt (Real.sqrt (linkChartMetric x p).det)|) K :=
    ((Real.continuous_sqrt.comp_continuousOn
      (Real.continuous_sqrt.comp_continuousOn (hdet.comp_continuousOn hg)))).abs
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hw).bddAbove
  exact ⟨⟨max 0 M, le_max_left _ _⟩, fun p hp =>
    (hM (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
private theorem firstJet_ae_zero_on_compact_interior {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkSobolev A 1)
    (hv : lowerLinkSobolevCLM A (show 0 ≤ 1 by decide) v = 0)
    (z : ℕ → LinkSobolev A 1) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → SmoothNormalSection A)
    (hu : ∀ n (t : LinkJetIndex A 1), ∀ᵐ p ∂(volume : Measure (Vec l)),
      (z n |>.val t) p = weightedJetComponent A (u n) t p)
    (i : Fin A.count) (a : Fin 1 → Fin d) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∀ᵐ p ∂((volume : Measure (Vec l)).restrict (interior K)),
      (v.val ⟨⟨1, by decide⟩, i, a⟩) p = 0 := by
  let x := A.param i
  let U : Opens (Vec l) := ⟨interior K, isOpen_interior⟩
  let μ := (volume : Measure (Vec l)).restrict U
  let ν := (volume : Measure (Vec l)).restrict K
  have hμν : μ ≤ ν := Measure.restrict_mono interior_subset le_rfl
  have hU : (U : Set (Vec l)) ⊆ x.source := interior_subset.trans hKi
  let f (n : ℕ) (p : Vec l) : Vec d := (u n |>.val (x p)).val
  have hf (n : ℕ) : ContDiffOn ℝ 1 (f n) x.source := (u n).property i 1
  have hd (n : ℕ) (p : Vec l) (hp : p ∈ x.source) : DifferentiableAt ℝ (f n) p :=
    ((hf n).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt one_ne_zero
  obtain ⟨T, hT⟩ := A.exists_fullChartCoordinateJetCLM hsphere
    (show 0 ≤ 0 by decide) i Fin.elim0 K hK hKi
  let R := lowerLinkSobolevCLM A (show 0 ≤ 1 by decide)
  have hrep₀ (n : ℕ) (t : LinkJetIndex A 0) :
      ∀ᵐ p ∂(volume : Measure (Vec l)),
        ((R (z n)).val t) p = weightedJetComponent A (u n) t p := by
    let t' : LinkJetIndex A 1 :=
      ⟨⟨t.1.val, by have ht := t.1.isLt; omega⟩, t.2⟩
    change ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((z n).val t') p = weightedJetComponent A (u n) t' p
    exact hu n t'
  have hTrep (n : ℕ) : (T (R (z n)) : Vec l → Vec d) =ᵐ[ν] f n := by
    change ∀ᵐ p ∂ν, (T (R (z n))) p = f n p
    simpa only [f, x, linkChartJet] using hT (R (z n)) (u n) (hrep₀ n)
  have hvalK (n : ℕ) : MemLp (f n) 2 ν := by
    change eLpNorm (f n) 2 ν < ⊤
    rw [← eLpNorm_congr_ae (hTrep n)]
    exact Lp.memLp (T (R (z n)))
  have hval (n : ℕ) : MemLp (f n) 2 μ := by
    change eLpNorm (f n) 2 μ < ⊤
    exact lt_of_le_of_lt (eLpNorm_mono_measure (f n) hμν) (hvalK n)
  have hvalNorm (n : ℕ) : ‖(hval n).toLp (f n)‖ ≤ ‖T (R (z n))‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hval n).coeFn_toLp, Lp.norm_def,
      eLpNorm_congr_ae (hTrep n)]
    have hfin : eLpNorm (f n) 2 ν < ⊤ := hvalK n
    exact ENNReal.toReal_mono hfin.ne (eLpNorm_mono_measure (f n) hμν)
  have hTR : Tendsto (fun n => T (R (z n))) atTop (𝓝 0) := by
    have h := (T.continuous.tendsto (R v)).comp ((R.continuous.tendsto v).comp hz)
    change Tendsto (fun n => T (R (z n))) atTop (𝓝 (T (R v))) at h
    rwa [show R v = 0 from hv, map_zero] at h
  have hvalLim : Tendsto (fun n => (hval n).toLp (f n)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) hvalNorm
        (tendsto_zero_iff_norm_tendsto_zero.mp hTR))
  obtain ⟨C, hC⟩ :=
    A.exists_eLpNorm_fderiv_le_full_compact_chart hsphere (show 1 ≤ 1 by decide)
      i K hK hKi
  have hderiv (n : ℕ) : MemLp (fderiv ℝ (f n)) 2 μ := by
    change eLpNorm (fderiv ℝ (f n)) 2 μ < ⊤
    have hle : eLpNorm (fderiv ℝ (f n)) 2 μ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ‖(z n).val‖ :=
      (eLpNorm_mono_measure (fderiv ℝ (f n)) hμν).trans
        (hC (u n) (z n).val (hu n))
    exact hle.trans_lt (lt_top_iff_ne_top.mpr
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top))
  let D (n : ℕ) := (hderiv n).toLp (fderiv ℝ (f n))
  have hdist (m n : ℕ) : dist (D m) (D n) ≤ (C : ℝ) * dist (z m) (z n) := by
    obtain ⟨w, hw, hwrep⟩ :=
      firstJet_rep_sub A hsphere (u m) (u n) (z m).val (z n).val (hu m) (hu n)
    let F (p : Vec l) : Vec d := (w.val (x p)).val
    have hF (p : Vec l) (hp : p ∈ U) :
        fderiv ℝ F p = fderiv ℝ (f m) p - fderiv ℝ (f n) p := by
      have heq : F = f m - f n := funext fun q => hw (x q)
      rw [heq]
      exact (((hd m p (hU hp)).hasFDerivAt).sub
        ((hd n p (hU hp)).hasFDerivAt)).fderiv
    have hae : ((D m - D n : Lp (Vec l →L[ℝ] Vec d) 2 μ) :
        Vec l → (Vec l →L[ℝ] Vec d)) =ᵐ[μ] fderiv ℝ F := by
      filter_upwards [Lp.coeFn_sub (D m) (D n), (hderiv m).coeFn_toLp,
        (hderiv n).coeFn_toLp, ae_restrict_mem (μ := (volume : Measure (Vec l)))
          U.isOpen.measurableSet] with p hsub hm hn hp
      change D m p = fderiv ℝ (f m) p at hm
      change D n p = fderiv ℝ (f n) p at hn
      calc
        (D m - D n) p = D m p - D n p := by
          simpa only [Pi.sub_apply] using hsub
        _ = fderiv ℝ (f m) p - fderiv ℝ (f n) p := congrArg₂ (· - ·) hm hn
        _ = fderiv ℝ F p := (hF p hp).symm
    have hmem : MemLp (fderiv ℝ F) 2 μ := by
      change eLpNorm (fderiv ℝ F) 2 μ < ⊤
      rw [← eLpNorm_congr_ae hae]
      exact Lp.memLp (D m - D n)
    have hle : eLpNorm (fderiv ℝ F) 2 μ ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ‖(z m).val - (z n).val‖ :=
      (eLpNorm_mono_measure (fderiv ℝ F) hμν).trans
        (hC w ((z m).val - (z n).val) hwrep)
    have heq : hmem.toLp (fderiv ℝ F) = D m - D n :=
      Lp.ext (hmem.coeFn_toLp.trans hae.symm)
    rw [dist_eq_norm, dist_eq_norm, ← heq]
    exact firstJet_norm_toLp_le hmem C _ (norm_nonneg _) hle
  have hCauchy : CauchySeq D := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hc : 0 < (C : ℝ) + 1 := by linarith only [C.coe_nonneg]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz.cauchySeq (ε / ((C : ℝ) + 1))
      (div_pos hε hc)
    refine ⟨N, fun m hm n hn => (hdist m n).trans_lt ?_⟩
    calc
      (C : ℝ) * dist (z m) (z n) ≤ ((C : ℝ) + 1) * dist (z m) (z n) :=
        mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
      _ < ε := by
        rw [mul_comm]
        exact (lt_div_iff₀ hc).mp (hN m hm n hn)
  obtain ⟨G, hG⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hGzero := eq_zero_of_local_L2_fderiv_limit U f (fun n => (hf n).mono hU)
    hval hderiv G hvalLim hG
  have hDlim : Tendsto D atTop (𝓝 0) := hGzero ▸ hG
  let t : LinkJetIndex A 1 := ⟨⟨1, by decide⟩, i, a⟩
  let L : LinkJetL2 A 1 →L[ℝ] Lp (Vec d) 2 μ :=
    (LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 U).comp
      (PiLp.proj (p := 2) (𝕜 := ℝ)
        (β := fun _ : LinkJetIndex A 1 => Lp (Vec d) 2 volume) t)
  obtain ⟨B, hB₀, hB⟩ :=
    A.exists_norm_linkFrameJet_one_le_fderiv_on_compact hsphere i K hK hKi
  obtain ⟨b, hb⟩ := firstJet_compact_weight_bound A i hK hKi
  let c : ℝ≥0 := b * ⟨B, hB₀⟩
  have hstored (n : ℕ) : ∀ᵐ p ∂μ, ‖L (z n).val p‖ ≤ (c : ℝ) * ‖D n p‖ := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) ((z n).val t),
      ae_restrict_of_ae (hu n t), (hderiv n).coeFn_toLp,
      ae_restrict_mem (μ := (volume : Measure (Vec l))) U.isOpen.measurableSet]
      with p hrestrict hjet hD hp
    change ‖(LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 U ((z n).val t)) p‖ ≤ _
    rw [hrestrict, hjet, hD]
    have hrev : ‖linkFrameJet x (u n).val 1 a p‖ ≤ B * ‖fderiv ℝ (f n) p‖ := by
      simpa only [linkChartJet, f, x] using hB (u n) p (interior_subset hp) a
    change ‖(A.integrationCell i).indicator
      (fun q => Real.sqrt (Real.sqrt (linkChartMetric x q).det) •
        linkFrameJet x (u n).val 1 a q) p‖ ≤ _
    by_cases hpCell : p ∈ A.integrationCell i
    · rw [Set.indicator_of_mem hpCell, norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (b : ℝ) * (B * ‖fderiv ℝ (f n) p‖) :=
          mul_le_mul (hb p (interior_subset hp)) hrev (norm_nonneg _) b.coe_nonneg
        _ = _ := by
          have hc : (c : ℝ) = (b : ℝ) * B :=
            NNReal.coe_mul b ⟨B, hB₀⟩
          rw [hc, mul_assoc]
    · rw [Set.indicator_of_notMem hpCell, norm_zero]
      exact mul_nonneg c.coe_nonneg (norm_nonneg _)
  have hzero : Tendsto (fun n => L (z n).val) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hlim : Tendsto (fun n => (c : ℝ) * ‖D n‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hDlim)
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => firstJet_lp_norm_le_of_ae (L (z n).val) (D n) c (hstored n)) hlim
  have hcont : Continuous (fun q : LinkSobolev A 1 => L q.val) :=
    L.continuous.comp continuous_subtype_val
  have hLv : L v.val = 0 := tendsto_nhds_unique ((hcont.tendsto v).comp hz) hzero
  have hrestr : LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 U (v.val t) = 0 := hLv
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) (v.val t),
    Lp.coeFn_zero (Vec d) (2 : ℝ≥0∞) μ] with p hp h0
  rw [hrestr] at hp
  exact hp.symm.trans h0

/-- A countable compact exhaustion in which every point lies in an interior. -/
private theorem firstJet_chart_exhaustion {l : ℕ} (S : Set (Vec l)) (hS : IsOpen S) :
    ∃ K : ℕ → Set (Vec l), (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ S) ∧ ∀ p ∈ S, ∃ n, p ∈ interior (K n) := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let K (n : ℕ) : Set (Vec l) := Metric.closedBall 0 n ∩
    (⋃ q ∈ Sᶜ, Metric.ball q (r n))ᶜ
  refine ⟨K, ?_, ?_, ?_⟩
  · intro n
    have ho : IsOpen (⋃ q ∈ Sᶜ, Metric.ball q (r n)) :=
      isOpen_iUnion fun q => isOpen_iUnion fun _ => Metric.isOpen_ball
    exact (isCompact_closedBall (0 : Vec l) n).of_isClosed_subset
      (Metric.isClosed_closedBall.inter ho.isClosed_compl) Set.inter_subset_left
  · intro n p hp
    by_contra h
    exact hp.2 (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
      ⟨h, Metric.mem_ball_self (hr n)⟩⟩)
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p hp
    obtain ⟨n, hn⟩ := exists_nat_gt (max (‖p‖ + 1) (2 / ε))
    have hn₁ := (le_max_left (‖p‖ + 1) (2 / ε)).trans_lt hn
    have hn₂ := (le_max_right (‖p‖ + 1) (2 / ε)).trans_lt hn
    have hrad : r n < ε / 2 := by
      have hnε := (div_lt_iff₀ hε).mp hn₂
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      nlinarith only [hnε, hε]
    refine ⟨n, mem_interior_iff_mem_nhds.mpr ?_⟩
    refine Filter.mem_of_superset (Metric.ball_mem_nhds p (lt_min zero_lt_one
      (half_pos hε))) ?_
    intro q hq
    have hq₁ := (Metric.mem_ball.mp hq).trans_le (min_le_left _ _)
    have hq₂ := (Metric.mem_ball.mp hq).trans_le (min_le_right _ _)
    refine ⟨?_, ?_⟩
    · apply Metric.mem_closedBall.mpr
      have htri := dist_triangle q p (0 : Vec l)
      rw [dist_zero_right p] at htri
      linarith only [htri, hq₁, hn₁]
    · intro hbad
      obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hbad
      obtain ⟨hyS, hqy⟩ := Set.mem_iUnion.mp hy
      have htri := dist_triangle y q p
      have hyq : dist y q < r n := by
        rw [dist_comm]
        exact Metric.mem_ball.mp hqy
      apply hyS (hball (Metric.mem_ball.mpr ?_))
      linarith only [htri, hyq, hq₂, hrad]

/-- A completed spherical link jet of order one is determined by its value jet. -/
theorem lowerLinkSobolevCLM_zero_one_injective {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    Function.Injective (lowerLinkSobolevCLM A (show 0 ≤ 1 by decide)) := by
  classical
  apply (lowerLinkSobolevCLM A (show 0 ≤ 1 by decide)).toLinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hv₀ : lowerLinkSobolevCLM A (show 0 ≤ 1 by decide) v = 0 :=
    LinearMap.mem_ker.mp hv
  have hvcl : v.val ∈ closure (smoothLinkJets A 1) := by
    have h : v.val ∈ closure
        ((Submodule.span ℝ (smoothLinkJets A 1) : Submodule ℝ (LinkJetL2 A 1)) :
          Set (LinkJetL2 A 1)) := v.property
    rwa [span_smoothLinkJets_eq A hsphere 1] at h
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.mp hvcl
  let z (n : ℕ) : LinkSobolev A 1 := ⟨y n, subset_closure (Submodule.subset_span (hy n))⟩
  let u (n : ℕ) : SmoothNormalSection A := Classical.choose (hy n)
  have hu (n : ℕ) (t : LinkJetIndex A 1) : ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((z n).val t) p = weightedJetComponent A (u n) t p :=
    Classical.choose_spec (hy n) t
  have hz : Tendsto z atTop (𝓝 v) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hylim ε hε
    exact ⟨N, fun n hn => hN n hn⟩
  have hfirst (i : Fin A.count) (a : Fin 1 → Fin d) :
      v.val ⟨⟨1, by decide⟩, i, a⟩ = 0 := by
    let t : LinkJetIndex A 1 := ⟨⟨1, by decide⟩, i, a⟩
    obtain ⟨K, hK, hKi, hcover⟩ :=
      firstJet_chart_exhaustion (A.param i).source (A.param i).open_source
    have hlocal (n : ℕ) : ∀ᵐ p ∂(volume : Measure (Vec l)),
        p ∈ interior (K n) → (v.val t) p = 0 :=
      (ae_restrict_iff' isOpen_interior.measurableSet).mp
        (firstJet_ae_zero_on_compact_interior A hsphere v hv₀ z hz u hu i a
          (K n) (hK n) (hKi n))
    have hall : ∀ᵐ p ∂(volume : Measure (Vec l)),
        ∀ n : ℕ, p ∈ interior (K n) → (v.val t) p = 0 :=
      ae_all_iff.mpr hlocal
    apply Lp.ext
    filter_upwards [hall, ae_eq_zero_off_integrationCell_linkSobolev A v t,
      Lp.coeFn_zero (Vec d) (2 : ℝ≥0∞) (volume : Measure (Vec l))]
      with p hp hout hzero
    rw [hzero]
    by_cases hcell : p ∈ A.integrationCell i
    · have hsrc : p ∈ (A.param i).source := by
        simp only [LinkAtlas.integrationCell, Set.mem_inter_iff, Set.mem_diff,
          Set.mem_setOf_eq, Set.mem_preimage] at hcell
        tauto
      obtain ⟨n, hn⟩ := hcover p hsrc
      exact hp n hn
    · exact hout hcell
  have hvalue : v.val = 0 := by
    ext t : 1
    rcases t with ⟨⟨j, hj⟩, i, a⟩
    rw [PiLp.zero_apply]
    interval_cases j
    · let t₀ : LinkJetIndex A 0 := ⟨⟨0, by decide⟩, i, a⟩
      have h := congrArg (fun q : LinkSobolev A 0 => q.val t₀) hv₀
      change v.val ⟨⟨0, hj⟩, i, a⟩ = (0 : LinkJetL2 A 0) t₀ at h
      simpa only [PiLp.zero_apply] using h
    · exact hfirst i a
  have hvzero : v = 0 := Subtype.ext hvalue
  rw [hvzero]
  exact (⊥ : Submodule ℝ (LinkSobolev A 1)).zero_mem

end

end Schauder
