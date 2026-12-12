import Schauder.Basic
import Schauder.Estimates.Translation.Trace.GradientSpineTrace
import Schauder.PDE.Radial.Flux.RadialFluxPrimitive
import Schauder.PDE.Radial.Lifting.RadialHolderLift

namespace Schauder

open Filter MeasureTheory
open scoped NNReal Topology

/-- The radial flux primitive preserves joint Hölder control and decays at the
spine, with both bounds scaled by the mass of the radial weight. -/
theorem radialFluxPrimitive_joint_bounds
    (k n d : ℕ) (hk : 2 ≤ k) (α : ℝ≥0) (hα : 0 < α) (hα1 : α < 1)
    (R : ℝ) (hR : 0 < R) (K : ℝ≥0) (g : Point n → Vec d)
    (hg : ∀ p ∈ cylinder n R, ∀ q ∈ cylinder n R,
      ‖g p - g q‖ ≤ (K : ℝ) * jointDist p q ^ (α : ℝ))
    (hspine : ∀ y ∈ Metric.ball (0 : Vec n) R, has_spine_value R g y 0) :
    let b : Point n → Vec d :=
      fun p => ∫ s in Set.Ioc (0 : ℝ) 1, s ^ (k - 2) • g (s * p.1, p.2)
    (∀ p ∈ cylinder n R,
      ‖b p‖ ≤ ((K : ℝ) / ((k : ℝ) - 1)) * p.1 ^ (α : ℝ)) ∧
    (∀ p ∈ cylinder n R, ∀ q ∈ cylinder n R,
      ‖b p - b q‖ ≤ ((K : ℝ) / ((k : ℝ) - 1)) * jointDist p q ^ (α : ℝ)) := by
  have hαreal : 0 < (α : ℝ) := hα
  have hK : 0 ≤ (K : ℝ) := K.coe_nonneg
  have hdecay (p : Point n) (hp : p ∈ cylinder n R) :
      ‖g p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ) := by
    let l : Filter ℝ := 𝓝[Set.Ioo (0 : ℝ) R] 0
    have hclosure : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) R) := by
      rw [closure_Ioo (ne_of_lt hR)]
      exact ⟨le_rfl, hR.le⟩
    haveI : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hclosure
    have hl : l ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
    have hmem : ∀ᶠ t in l, t ∈ Set.Ioo (0 : ℝ) R := self_mem_nhdsWithin
    have hline : Tendsto (fun t : ℝ => (t, p.2)) l
        (𝓝[cylinder n R] (0, p.2)) := by
      refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
      · have hc : ContinuousAt (fun t : ℝ => (t, p.2)) 0 :=
          (continuous_id.prodMk continuous_const).continuousAt
        exact hc.tendsto.mono_left hl
      · filter_upwards [hmem] with t ht
        exact ⟨ht, hp.2⟩
    have hgline : Tendsto (fun t : ℝ => g (t, p.2)) l (𝓝 0) :=
      (hspine p.2 hp.2).comp hline
    have hleft : Tendsto (fun t : ℝ => ‖g p - g (t, p.2)‖) l (𝓝 ‖g p‖) := by
      simpa only [sub_zero] using (tendsto_const_nhds.sub hgline).norm
    have habs : ContinuousAt (fun t : ℝ => |p.1 - t|) 0 :=
      (continuous_const.sub continuous_id).abs.continuousAt
    have hc : ContinuousAt (fun t : ℝ => (K : ℝ) * |p.1 - t| ^ (α : ℝ)) 0 :=
      continuous_const.continuousAt.mul (habs.rpow_const (Or.inr hαreal.le))
    have hright : Tendsto (fun t : ℝ => (K : ℝ) * |p.1 - t| ^ (α : ℝ)) l
        (𝓝 ((K : ℝ) * p.1 ^ (α : ℝ))) := by
      simpa only [sub_zero, abs_of_pos hp.1.1] using hc.tendsto.mono_left hl
    apply le_of_tendsto_of_tendsto hleft hright
    filter_upwards [hmem] with t ht
    have hq : (t, p.2) ∈ cylinder n R := ⟨ht, hp.2⟩
    simpa only [jointDist, sub_self, norm_zero, add_zero] using hg p hp (t, p.2) hq

  have hgcont : ContinuousOn g (cylinder n R) := by
    intro p hp
    refine Metric.continuousWithinAt_iff.mpr ?_
    intro ε hε
    let ω : ℝ → ℝ := fun t => (K : ℝ) * (2 * t) ^ (α : ℝ)
    have hbase : ContinuousAt (fun t : ℝ => 2 * t) 0 :=
      continuous_const.continuousAt.mul continuous_id.continuousAt
    have hω : ContinuousAt ω 0 :=
      continuous_const.continuousAt.mul (hbase.rpow_const (Or.inr hαreal.le))
    have hω₀ : ω 0 = 0 := by
      simp only [ω, mul_zero, Real.zero_rpow hαreal.ne']
    obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hω ε hε
    refine ⟨δ, hδ, ?_⟩
    intro q hq hqp
    have hd : dist (dist q p) 0 < δ := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (dist_nonneg (x := q) (y := p))]
        using hqp
    have hωqp : dist (ω (dist q p)) (ω 0) < ε := @hsmall (dist q p) hd
    rw [hω₀, Real.dist_eq, sub_zero] at hωqp
    have hrad : |q.1 - p.1| ≤ dist q p := by
      rw [← Real.dist_eq, Prod.dist_eq]
      exact le_max_left _ _
    have htan : ‖q.2 - p.2‖ ≤ dist q p := by
      rw [← dist_eq_norm, Prod.dist_eq]
      exact le_max_right _ _
    have hjoint : jointDist q p ≤ 2 * dist q p := by
      rw [jointDist, two_mul]
      exact add_le_add hrad htan
    calc
      dist (g q) (g p) = ‖g q - g p‖ := dist_eq_norm _ _
      _ ≤ (K : ℝ) * jointDist q p ^ (α : ℝ) := hg q hq p hp
      _ ≤ ω (dist q p) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _))
            hjoint hαreal.le) hK
      _ ≤ |ω (dist q p)| := le_abs_self _
      _ < ε := hωqp

  let S : Set ℝ := Set.Ioc 0 1
  let μ : Measure ℝ := volume.restrict S
  let w : ℝ → ℝ := fun s => s ^ (k - 2)
  let F (p : Point n) (s : ℝ) : Vec d := w s • g (s * p.1, p.2)
  have hS : MeasurableSet S := measurableSet_Ioc
  have hmem : ∀ᵐ s ∂μ, s ∈ S := ae_restrict_mem hS
  have hscale {p : Point n} (hp : p ∈ cylinder n R) {s : ℝ} (hs : s ∈ S) :
      (s * p.1, p.2) ∈ cylinder n R :=
    ⟨⟨mul_pos hs.1 hp.1.1,
      (mul_le_of_le_one_left hp.1.1.le hs.2).trans_lt hp.1.2⟩, hp.2⟩
  have hcontract (p q : Point n) {s : ℝ} (hs : s ∈ S) :
      jointDist (s * p.1, p.2) (s * q.1, q.2) ≤ jointDist p q := by
    change |s * p.1 - s * q.1| + ‖p.2 - q.2‖ ≤ |p.1 - q.1| + ‖p.2 - q.2‖
    rw [← mul_sub, abs_mul, abs_of_nonneg hs.1.le]
    have hradial : s * |p.1 - q.1| ≤ |p.1 - q.1| :=
      mul_le_of_le_one_left (abs_nonneg _) hs.2
    exact add_le_add hradial (le_refl ‖p.2 - q.2‖)
  have hwcont : Continuous w := continuous_id.pow (k - 2)
  have hwint : Integrable w μ := (hwcont.intervalIntegrable 0 1).1
  have hkden : ((k - 2 : ℕ) : ℝ) + 1 = (k : ℝ) - 1 := by
    have hcast := congrArg (fun j : ℕ => (j : ℝ)) (Nat.sub_add_cancel hk)
    push_cast at hcast
    linarith only [hcast]
  have hwval : (∫ s, w s ∂μ) = 1 / ((k : ℝ) - 1) := by
    change (∫ s in Set.Ioc (0 : ℝ) 1, s ^ (k - 2)) = _
    rw [← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num), integral_pow]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero (k - 2)), sub_zero,
      Nat.cast_add, Nat.cast_one, hkden]

  have hFrad {p : Point n} (hp : p ∈ cylinder n R) {s : ℝ} (hs : s ∈ S) :
      ‖F p s‖ ≤ ((K : ℝ) * p.1 ^ (α : ℝ)) * w s := by
    have hsα : s ^ (α : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow hs.1.le hs.2 hαreal.le
    have hpow : (s * p.1) ^ (α : ℝ) ≤ p.1 ^ (α : ℝ) := by
      rw [Real.mul_rpow hs.1.le hp.1.1.le]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hp.1.1.le _) hsα
    have hwnonneg : 0 ≤ w s := pow_nonneg hs.1.le _
    change ‖w s • g (s * p.1, p.2)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hwnonneg, mul_comm (w s)]
    exact mul_le_mul_of_nonneg_right
      ((hdecay _ (hscale hp hs)).trans (mul_le_mul_of_nonneg_left hpow hK)) hwnonneg
  have hFint {p : Point n} (hp : p ∈ cylinder n R) : Integrable (F p) μ := by
    have hline : Continuous (fun s : ℝ => (s * p.1, p.2)) :=
      (continuous_id.mul continuous_const).prodMk continuous_const
    have hgline : ContinuousOn (fun s : ℝ => g (s * p.1, p.2)) S :=
      hgcont.comp hline.continuousOn (fun _ hs => hscale hp hs)
    have hwS : ContinuousOn w S := hwcont.continuousOn
    have hFc : ContinuousOn (F p) S := by
      change ContinuousOn (fun s : ℝ => w s • g (s * p.1, p.2)) S
      exact hwS.smul hgline
    refine (hwint.const_mul ((K : ℝ) * p.1 ^ (α : ℝ))).mono'
      (hFc.aestronglyMeasurable hS) ?_
    filter_upwards [hmem] with s hs
    exact hFrad hp hs
  have hintegrate (U : ℝ → Vec d) (hU : Integrable U μ) (C : ℝ)
      (hbound : ∀ s ∈ S, ‖U s‖ ≤ C * w s) :
      ‖∫ s, U s ∂μ‖ ≤ C / ((k : ℝ) - 1) := by
    have hae : ∀ᵐ s ∂μ, ‖U s‖ ≤ C * w s := by
      filter_upwards [hmem] with s hs
      exact hbound s hs
    calc
      ‖∫ s, U s ∂μ‖ ≤ ∫ s, ‖U s‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ s, C * w s ∂μ := integral_mono_ae hU.norm (hwint.const_mul C) hae
      _ = C / ((k : ℝ) - 1) := by
        rw [integral_const_mul, hwval]
        simp only [div_eq_mul_inv, one_mul]

  constructor
  · intro p hp
    change ‖∫ s, F p s ∂μ‖ ≤ ((K : ℝ) / ((k : ℝ) - 1)) * p.1 ^ (α : ℝ)
    calc
      _ ≤ ((K : ℝ) * p.1 ^ (α : ℝ)) / ((k : ℝ) - 1) :=
        hintegrate _ (hFint hp) _ (fun _ hs => hFrad hp hs)
      _ = _ := by simp only [div_eq_mul_inv]; ring
  · intro p hp q hq
    change ‖(∫ s, F p s ∂μ) - (∫ s, F q s ∂μ)‖ ≤
      ((K : ℝ) / ((k : ℝ) - 1)) * jointDist p q ^ (α : ℝ)
    rw [← integral_sub (hFint hp) (hFint hq)]
    calc
      _ ≤ ((K : ℝ) * jointDist p q ^ (α : ℝ)) / ((k : ℝ) - 1) := by
        refine hintegrate _ ((hFint hp).sub (hFint hq)) _ ?_
        intro s hs
        have hwnonneg : 0 ≤ w s := pow_nonneg hs.1.le _
        have hpow :
            jointDist (s * p.1, p.2) (s * q.1, q.2) ^ (α : ℝ) ≤
              jointDist p q ^ (α : ℝ) :=
          Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _))
            (hcontract p q hs) hαreal.le
        change ‖w s • g (s * p.1, p.2) - w s • g (s * q.1, q.2)‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hwnonneg,
          mul_comm (w s)]
        exact mul_le_mul_of_nonneg_right
          ((hg _ (hscale hp hs) _ (hscale hq hs)).trans
            (mul_le_mul_of_nonneg_left hpow hK)) hwnonneg
      _ = _ := by simp only [div_eq_mul_inv]; ring

end Schauder
