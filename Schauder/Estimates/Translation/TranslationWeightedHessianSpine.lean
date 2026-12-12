import Schauder.Basic
import Schauder.Estimates.Translation.Trace.GradientSpineTrace
import Schauder.Estimates.Translation.Trace.WeightedHessianTrace

namespace Schauder

open Filter Set
open scoped ENNReal NNReal Topology

/-- Joint Hölder bounds on the gradient and weighted Hessian force the
weighted Hessian to have zero joint spine trace. -/
theorem weightedHessian_spine_zero_of_cylHolder {n d : ℕ} {α : ℝ≥0}
    {R : ℝ} {z : Point n → Vec d} (hα : 0 < α) (hR : 0 < R)
    (hz : ContDiffOn ℝ 2 z (cylinder n R))
    (hgrad : cylHolder α R (cylGradient z) < ⊤)
    (hhess : cylHolder α R (weightedHessian z) < ⊤) :
    ∀ y ∈ Metric.ball (0 : Vec n) R, has_spine_value R (weightedHessian z) y 0 := by
  intro y hy
  obtain ⟨G, hG⟩ := exists_spine_value_of_cylHolder hα hR hgrad hy
  obtain ⟨H, hH⟩ := exists_spine_value_of_cylHolder hα hR hhess hy
  unfold has_spine_value at hG hH
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hEntry (i j : Fin (n + 1)) (a : Fin d) : H i j a = 0 := by
    classical
    let l : Filter ℝ := 𝓝[>] (0 : ℝ)
    letI : l.NeBot := by
      dsimp [l]
      infer_instance
    let v : Point n := coordDir n i
    have hv : 0 ≤ v.1 ∧ v.1 ≤ 1 := by
      dsimp [v]
      induction i using Fin.cases with
      | zero => simp [coordDir, radialDir]
      | succ k => simp [coordDir, tangentDir]
    let p (r t : ℝ) : Point n := (r, y) + (r * t) • v
    have hPath (c : ℝ → ℝ) (hc : ∀ r, c r ∈ Icc (0 : ℝ) 1) :
        Tendsto (fun r => p r (c r)) l (𝓝[cylinder n R] (0, y)) :=
      tendsto_scaled_spine_segment hR v hv.1 y hy c hc
    have hInside : ∀ᶠ r in l, ∀ t ∈ Icc (0 : ℝ) 1, p r t ∈ cylinder n R := by
      let c (r : ℝ) : ℝ :=
        if h : ∃ t ∈ Icc (0 : ℝ) 1, p r t ∉ cylinder n R then
          Classical.choose h
        else 0
      have hc (r : ℝ) : c r ∈ Icc (0 : ℝ) 1 := by
        by_cases h : ∃ t ∈ Icc (0 : ℝ) 1, p r t ∉ cylinder n R
        · simpa only [c, dif_pos h] using (Classical.choose_spec h).1
        · have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
          simpa only [c, dif_neg h] using hzero
      have hmem : ∀ᶠ r in l, p r (c r) ∈ cylinder n R :=
        (tendsto_nhdsWithin_iff.mp (hPath c hc)).2
      filter_upwards [hmem] with r hr
      intro t ht
      by_contra hnot
      have h : ∃ t ∈ Icc (0 : ℝ) 1, p r t ∉ cylinder n R := ⟨t, ht, hnot⟩
      exact (Classical.choose_spec h).2 (by simpa only [c, dif_pos h] using hr)
    let L : Vec d →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) a
    let LG : PiLp 2 (fun _ : Fin (n + 1) => Vec d) →L[ℝ] ℝ :=
      L.comp (PiLp.proj 2 (fun _ : Fin (n + 1) => Vec d) j)
    let LH : PiLp 2 (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => Vec d))
        →L[ℝ] ℝ :=
      LG.comp
        (PiLp.proj 2 (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => Vec d)) i)
    let g : Point n → Vec d := dirDeriv (coordDir n j) z
    let U (r t : ℝ) : ℝ := L (g (p r t))
    let D (r t : ℝ) : ℝ := L (fderiv ℝ g (p r t) (r • v))
    let w (_ t : ℝ) : ℝ := 1 + t * v.1
    have hp' (r t : ℝ) : HasDerivAt (p r) (r • v) t := by
      have hpEq : p r = (fun _ : ℝ => ((r, y) : Point n)) +
          (fun s : ℝ => s • (r • v)) := by
        funext s
        change (r, y) + (r * s) • v = (r, y) + s • (r • v)
        rw [smul_smul, mul_comm s r]
      rw [hpEq]
      simpa only [id_eq, one_smul, zero_add] using
        (hasDerivAt_const t ((r, y) : Point n)).add
          ((hasDerivAt_id t).smul_const (r • v))
    have hDeriv (r t : ℝ) (ht : p r t ∈ cylinder n R) :
        HasDerivAt (U r) (D r t) t := by
      have hzAt : ContDiffAt ℝ 2 z (p r t) :=
        hz.contDiffAt (hOpen.mem_nhds ht)
      have hfAt : ContDiffAt ℝ 1 (fderiv ℝ z) (p r t) :=
        hzAt.fderiv_right (by norm_num)
      have hgAt : ContDiffAt ℝ 1 g (p r t) := by
        change ContDiffAt ℝ 1 (fun q => fderiv ℝ z q (coordDir n j)) (p r t)
        exact hfAt.clm_apply contDiffAt_const
      have hg' : HasFDerivAt g (fderiv ℝ g (p r t)) (p r t) :=
        (hgAt.differentiableAt (by norm_num)).hasFDerivAt
      exact (L.hasFDerivAt.comp (p r t) hg').comp_hasDerivAt t (hp' r t)
    have hU : ∀ᶠ r in l, ContinuousOn (U r) (Icc 0 1) ∧
        ∀ t ∈ Ioo 0 1, HasDerivAt (U r) (D r t) t := by
      filter_upwards [hInside] with r hr
      refine ⟨fun t ht => (hDeriv r t (hr t ht)).continuousAt.continuousWithinAt, ?_⟩
      intro t ht
      exact hDeriv r t (hr t ⟨ht.1.le, ht.2.le⟩)
    have hw : ∀ᶠ r in l, ∀ t ∈ Ioo 0 1, |w r t| ≤ (2 : ℝ) := by
      refine Eventually.of_forall fun r t ht => ?_
      have hm : t * v.1 ≤ 1 := by
        simpa only [one_mul] using mul_le_mul ht.2.le hv.2 hv.1 zero_le_one
      change |1 + t * v.1| ≤ 2
      rw [abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg ht.1.le hv.1))]
      linarith only [hm]
    have hULim (c : ℝ → ℝ) (hc : ∀ r, c r ∈ Icc (0 : ℝ) 1) :
        Tendsto (fun r => U r (c r)) l (𝓝 (LG G)) :=
      LG.continuous.continuousAt.tendsto.comp (hG.comp (hPath c hc))
    have hDiff : Tendsto (fun r => U r 1 - U r 0) l (𝓝 0) := by
      simpa only [sub_self] using
        (hULim (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)).sub
          (hULim (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩))
    have hWeighted (r t : ℝ) : w r t * D r t = LH (weightedHessian z (p r t)) := by
      change (1 + t * v.1) * L (fderiv ℝ g (p r t) (r • v)) =
        L ((p r t).1 • fderiv ℝ g (p r t) v)
      rw [map_smul, map_smul, map_smul]
      change (1 + t * v.1) * (r * L (fderiv ℝ g (p r t) v)) =
        (r + (r * t) * v.1) * L (fderiv ℝ g (p r t) v)
      ring
    have hLimit (c : ℝ → ℝ) (hc : ∀ r, c r ∈ Ioo (0 : ℝ) 1) :
        Tendsto (fun r => w r (c r) * D r (c r)) l (𝓝 (LH H)) := by
      have hlim : Tendsto (fun r => LH (weightedHessian z (p r (c r)))) l (𝓝 (LH H)) :=
        LH.continuous.continuousAt.tendsto.comp
          (hH.comp (hPath c fun r => ⟨(hc r).1.le, (hc r).2.le⟩))
      exact hlim.congr' (Eventually.of_forall fun r => (hWeighted r (c r)).symm)
    exact weighted_segment_derivative_limit_zero l U D w (by norm_num) hU hw hDiff hLimit
  have hZero : H = 0 := by
    ext i j a : 3
    exact hEntry i j a
  rw [hZero] at hH
  exact hH

end Schauder
