import Mathlib

/-!
# Differentiability from locally uniform limits with uniform Hölder derivatives
-/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Hölder derivative on a convex domain controls the linearization error. -/
theorem norm_taylor_error_le_of_holder_derivative
    {s : Set X} (hs : Convex ℝ s) {f : X → E} {D : X → X →L[ℝ] E}
    {α M : ℝ} (hα : 0 ≤ α) (hM : 0 ≤ M)
    (hf : ∀ z ∈ s, HasFDerivAt f (D z) z)
    (hD : ∀ x ∈ s, ∀ y ∈ s, ‖D y - D x‖ ≤ M * ‖y - x‖ ^ α)
    {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - D x (y - x)‖ ≤ M * ‖y - x‖ ^ α * ‖y - x‖ := by
  let U := s ∩ closedBall x ‖y - x‖
  let g (z : X) := f z - D x (z - x)
  have hg (z : X) (hz : z ∈ U) : HasFDerivAt g (D z - D x) z := by
    have hL : HasFDerivAt (fun w => D x (w - x)) (D x) z := by
      simp only [map_sub]
      exact (D x).hasFDerivAt.sub_const (D x x)
    exact (hf z hz.1).sub hL
  have hBound (z : X) (hz : z ∈ U) : ‖fderiv ℝ g z‖ ≤ M * ‖y - x‖ ^ α := by
    rw [(hg z hz).fderiv]
    have hdist : ‖z - x‖ ≤ ‖y - x‖ := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hz.2
    exact (hD x hx z hz.1).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hdist hα) hM)
  have hxU : x ∈ U := ⟨hx, mem_closedBall_self (norm_nonneg _)⟩
  have hyU : y ∈ U := ⟨hy, by rw [Metric.mem_closedBall, dist_eq_norm]⟩
  have h := (hs.inter (convex_closedBall x ‖y - x‖)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hg z hz).differentiableAt) hBound hxU hyU
  have he : f y - f x - D x (y - x) = g y - g x := by
    simp only [g, sub_self, map_zero, sub_zero]
    abel
  rw [he]
  exact h

/-- Uniform closeness of two functions on a larger ball controls the
difference of the linearizations on the inner ball. This estimate does
not require compactness in the target Banach space. -/
theorem opNorm_sub_le_of_uniform_taylor
    {f g : X → E} {A B : X →L[ℝ] E} {a x : X} {R r h α M ε : ℝ}
    (hh : 0 < h) (hFit : r + h ≤ R) (hx : x ∈ ball a r)
    (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hf : ∀ y ∈ ball a R, ‖f y - f x - A (y - x)‖ ≤ M * ‖y - x‖ ^ α * ‖y - x‖)
    (hg : ∀ y ∈ ball a R, ‖g y - g x - B (y - x)‖ ≤ M * ‖y - x‖ ^ α * ‖y - x‖)
    (hClose : ∀ y ∈ ball a R, ‖f y - g y‖ ≤ ε) :
    ‖A - B‖ ≤ (ε + ε + M * h ^ α * h + M * h ^ α * h) / h := by
  have hC : 0 ≤ (ε + ε + M * h ^ α * h + M * h ^ α * h) / h := by positivity
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hC
  intro v hv
  let y := x + h • v
  have he : y - x = h • v := add_sub_cancel_left x _
  have hnorm : ‖y - x‖ = h := by
    rw [he, norm_smul, hv, Real.norm_of_nonneg hh.le, mul_one]
  have hDist : dist y x = h := by rw [dist_eq_norm, hnorm]
  have hy : y ∈ ball a R := by
    rw [mem_ball]
    have h := dist_triangle y x a
    have hx' := mem_ball.mp hx
    linarith only [h, hx', hDist, hFit]
  have hxR : x ∈ ball a R :=
    ball_subset_ball (by linarith only [hFit, hh]) hx
  have hfE := hf y hy
  have hgE := hg y hy
  rw [hnorm, he] at hfE hgE
  have hLin : ‖(A - B) (h • v)‖ = ‖(A - B) v‖ * h := by
    rw [map_smul, norm_smul, Real.norm_of_nonneg hh.le, mul_comm]
  apply (le_div_iff₀ hh).mpr
  rw [← hLin]
  have hEq : (A - B) (h • v) =
      (f y - g y) - (f x - g x) - (f y - f x - A (h • v)) + (g y - g x - B (h • v)) := by
    change A (h • v) - B (h • v) = _
    abel
  rw [hEq]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (hClose y hy) (hClose x hxR))) hfE)) hgE)

variable [CompleteSpace E]

/-- Uniformly convergent functions with a uniform Hölder bound on their
derivatives have uniformly convergent derivatives on smaller balls. The
limit is the genuine Fréchet derivative, including for Hilbert targets. -/
theorem exists_tendstoUniformlyOn_derivative_of_uniform_holder
    {a : X} {r R α M : ℝ} (hrR : r < R) (hα : 0 < α) (hM : 0 ≤ M)
    {f : ℕ → X → E} {D : ℕ → X → X →L[ℝ] E} {g : X → E}
    (hfg : TendstoUniformlyOn f g atTop (ball a R))
    (hf : ∀ i, ∀ x ∈ ball a R, HasFDerivAt (f i) (D i x) x)
    (hD : ∀ i, ∀ x ∈ ball a R, ∀ y ∈ ball a R, ‖D i y - D i x‖ ≤ M * ‖y - x‖ ^ α) :
    ∃ G : X → X →L[ℝ] E,
      TendstoUniformlyOn D G atTop (ball a r) ∧ ∀ x ∈ ball a r, HasFDerivAt g (G x) x := by
  have hSub : ball a r ⊆ ball a R := ball_subset_ball hrR.le
  have hCauchy : UniformCauchySeqOn D atTop (ball a r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    have hCont : ContinuousAt (fun h : ℝ => M * h ^ α) 0 :=
      continuous_const.continuousAt.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
    have hlim : Tendsto (fun h : ℝ => M * h ^ α) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow hα.ne', mul_zero] using hCont.tendsto
    have hSmall : ∀ᶠ h in 𝓝[>] (0 : ℝ), M * h ^ α < ε / 8 :=
      (hlim.mono_left nhdsWithin_le_nhds).eventually_lt_const (by linarith only [hε])
    have hNear : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < R - r :=
      (show ∀ᶠ h in 𝓝 (0 : ℝ), h < R - r from Iio_mem_nhds (sub_pos.mpr hrR)).filter_mono
        nhdsWithin_le_nhds
    have hPos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    obtain ⟨h, hh, hnear, he⟩ :=
      (hPos.and (hNear.and hSmall)).exists
    have hh₀ : 0 < h := hh
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.mp hfg (ε * h / 16) (by positivity))
    refine ⟨N, ?_⟩
    intro m hm n hn x hx
    have hBound (y : X) (hy : y ∈ ball a R) : ‖f m y - f n y‖ ≤ ε * h / 8 := by
      rw [← dist_eq_norm]
      have h := dist_triangle (f m y) (g y) (f n y)
      rw [dist_comm (f m y) (g y)] at h
      linarith only [h, hN m hm y hy, hN n hn y hy]
    have hmT (y : X) (hy : y ∈ ball a R) := norm_taylor_error_le_of_holder_derivative
      (convex_ball a R) hα.le hM (hf m) (hD m) (hSub hx) hy
    have hnT (y : X) (hy : y ∈ ball a R) := norm_taylor_error_le_of_holder_derivative
      (convex_ball a R) hα.le hM (hf n) (hD n) (hSub hx) hy
    rw [dist_eq_norm]
    refine (opNorm_sub_le_of_uniform_taylor hh₀ (by linarith only [hnear])
      hx hM (by positivity) hmT hnT hBound).trans_lt ?_
    exact (div_lt_iff₀ hh₀).mpr (by
      linarith only [mul_lt_mul_of_pos_right he hh₀, mul_pos hε hh₀])
  classical
  let G (x : X) := if hx : x ∈ ball a r then
    Classical.choose (cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hx)) else 0
  have hDlim : TendstoUniformlyOn D G atTop (ball a r) := by
    apply hCauchy.tendstoUniformlyOn_of_tendsto
    intro x hx
    simpa only [G, dite_eq_left hx] using
      Classical.choose_spec (cauchySeq_tendsto_of_complete (hCauchy.cauchySeq hx))
  refine ⟨G, hDlim, ?_⟩
  intro x hx
  exact hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hDlim
    (fun i x hx => hf i x (hSub hx)) (fun x hx => hfg.tendsto_at (hSub hx)) hx

end Schauder.Analyticity
