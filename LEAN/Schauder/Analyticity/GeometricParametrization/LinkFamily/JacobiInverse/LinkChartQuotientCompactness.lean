import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationDerivativeLimit
import Schauder.Geometry.Link.Charts.LinkCharts
import TauCeti.Topology.MetricSpace.Holder

/-! # Passing interior Hölder bounds from difference quotients to derivatives -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff NNReal Topology

variable {n : ℕ}

/-- Difference quotients of a continuously differentiable function converge uniformly
on a ball whose enlargement is contained in the differentiability region. -/
private theorem tendstoUniformlyOn_chartDifferenceQuotient {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Vec n → E} {c : Vec n} {r : ℝ}
    (hr : 0 < r) (hf : ContDiffOn ℝ 1 f (ball c (3 * r))) (e : Vec n) (he : ‖e‖ = 1)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0))
    (hspos : ∀ i, 0 < s i) (hsle : ∀ i, s i ≤ r) :
    TendstoUniformlyOn (fun i x => (s i)⁻¹ • (f (x + s i • e) - f x))
      (fun x => fderiv ℝ f x e) atTop (ball c r) := by
  have hdomain : closedBall c (2 * r) ⊆ ball c (3 * r) :=
    closedBall_subset_ball (by linarith)
  have huc := (isCompact_closedBall c (2 * r)).uniformContinuousOn_of_continuous
    ((hf.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hdomain)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  filter_upwards [hs.eventually_lt_const hδ] with i hi x hx
  let t := s i
  have ht : 0 < t := hspos i
  have hy : x + t • e ∈ closedBall x t := by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, he,
      Real.norm_of_nonneg ht.le, mul_one]
  have hbox : closedBall x t ⊆ closedBall c (2 * r) := by
    intro y hy
    rw [mem_ball] at hx
    rw [mem_closedBall]
    have h := dist_triangle y x c
    linarith only [h, mem_closedBall.mp hy, hx, hsle i]
  have hx' : x ∈ closedBall x t := mem_closedBall_self ht.le
  let g := fun y => f y - fderiv ℝ f x (y - x)
  have hg (y : Vec n) (hy : y ∈ closedBall x t) :
      HasFDerivAt g (fderiv ℝ f y - fderiv ℝ f x) y := by
    have hlinear : HasFDerivAt (fun z => fderiv ℝ f x (z - x)) (fderiv ℝ f x) y := by
      simpa only [map_sub] using (fderiv ℝ f x).hasFDerivAt.sub_const (fderiv ℝ f x x)
    exact (((hf.contDiffAt (isOpen_ball.mem_nhds (hdomain (hbox hy)))).differentiableAt
      one_ne_zero).hasFDerivAt).sub hlinear
  have htaylor := (convex_closedBall x t).norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hg y hy).differentiableAt)
    (fun y hy => by
      rw [(hg y hy).fderiv, ← dist_eq_norm]
      exact (hmod y (hbox hy) x (hbox hx') ((mem_closedBall.mp hy).trans_lt hi)).le)
    hx' hy
  have htaylor' : ‖f (x + t • e) - f x - t • fderiv ℝ f x e‖ ≤ (ε / 2) * t := by
    simpa only [g, add_sub_cancel_left, sub_self, map_zero, sub_zero, map_smul, norm_smul,
      he, Real.norm_of_nonneg ht.le, mul_one, sub_right_comm] using htaylor
  have hid :
      t⁻¹ • (f (x + t • e) - f x) - fderiv ℝ f x e =
        t⁻¹ • (f (x + t • e) - f x - t • fderiv ℝ f x e) := by
    simp only [smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  rw [dist_comm]
  change dist (t⁻¹ • (f (x + t • e) - f x)) (fderiv ℝ f x e) < ε
  rw [dist_eq_norm, hid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
  calc
    _ ≤ t⁻¹ * ((ε / 2) * t) := mul_le_mul_of_nonneg_left htaylor' (by positivity)
    _ = ε / 2 := by rw [mul_comm (ε / 2), ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
    _ < ε := by linarith

/-- A uniform Hölder bound for the Hessians of a height's difference quotients
gives the same bound for the Hessian of its partial derivative on a smaller ball. -/
theorem contDiffOn_two_and_holder_chartPartial_of_differenceQuotients
    {z : Vec n → ℝ} {c : Vec n} {r : ℝ} (hr : 0 < r)
    (hz : ContDiffOn ℝ 2 z (ball c (3 * r))) (k : Fin n)
    {β H : ℝ≥0} (hβ : 0 < β)
    (hH : ∀ h : ℝ, 0 < h → h ≤ r →
      HolderOnWith H β
        (iteratedFDeriv ℝ 2 (fun x => h⁻¹ • (z (x + h • EuclideanSpace.single k 1) - z x)))
        (closedBall c r)) :
    ContDiffOn ℝ 2 (chartPartial k z) (ball c (r / 2)) ∧
      HolderOnWith H β (iteratedFDeriv ℝ 2 (chartPartial k z)) (ball c (r / 2)) := by
  let e := EuclideanSpace.single k (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  let s (i : ℕ) := r * (1 / ((i : ℝ) + 1))
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul r
  have hspos (i : ℕ) : 0 < s i := by dsimp [s]; positivity
  have hsle (i : ℕ) : s i ≤ r := by
    apply mul_le_of_le_one_right hr.le
    rw [div_le_one (by positivity : (0 : ℝ) < i + 1)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg i)
  let q (i : ℕ) (x : Vec n) := (s i)⁻¹ • (z (x + s i • e) - z x)
  have hloc : ball c r ⊆ ball c (3 * r) := ball_subset_ball (by linarith)
  have hshift (i : ℕ) {x : Vec n} (hx : x ∈ ball c r) :
      x + s i • e ∈ ball c (3 * r) := by
    have h := dist_triangle (x + s i • e) x c
    have hstep : dist (x + s i • e) x = s i := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (hspos i).le, he, mul_one]
    rw [mem_ball]
    linarith only [h, hstep, hsle i, mem_ball.mp hx, hr]
  have hq (i : ℕ) : ContDiffOn ℝ 2 (q i) (ball c r) :=
    (((hz.comp ((contDiff_id.add contDiff_const).contDiffOn) (fun _ hx => hshift i hx)).sub
      (hz.mono hloc)).const_smul _)
  have hqF (i : ℕ) (x : Vec n) (hx : x ∈ ball c r) :
      fderiv ℝ (q i) x = (s i)⁻¹ • (fderiv ℝ z (x + s i • e) - fderiv ℝ z x) := by
    have hd (y : Vec n) (hy : y ∈ ball c (3 * r)) :=
      ((hz.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by norm_num : (2 : WithTop ℕ∞) ≠ 0)).hasFDerivAt
    have hcomp := (hd _ (hshift i hx)).comp x ((hasFDerivAt_id x).add_const (s i • e))
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact ((hcomp.sub (hd x (hloc hx))).const_smul (s i)⁻¹).fderiv
  let D := fun x => fderiv ℝ (fderiv ℝ z) x e
  have hD : TendstoUniformlyOn (fun i => fderiv ℝ (q i)) D atTop (ball c r) := by
    apply (tendstoUniformlyOn_chartDifferenceQuotient hr
      (hz.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)) e he hs hspos hsle).congr
    exact Eventually.of_forall fun i x hx => (hqF i x hx).symm
  have hqLim : TendstoUniformlyOn q (chartPartial k z) atTop (ball c r) :=
    tendstoUniformlyOn_chartDifferenceQuotient hr (hz.of_le (by norm_num)) e he hs hspos hsle
  have hfirst (x : Vec n) (hx : x ∈ ball c r) : HasFDerivAt (chartPartial k z) (D x) x :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball hD
      (fun i y hy => ((hq i).contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt
        (by norm_num) |>.hasFDerivAt)
      (fun y hy => hqLim.tendsto_at hy) hx
  let J := (continuousMultilinearCurryRightEquiv' ℝ 1 (Vec n) ℝ).trans
    (continuousMultilinearCurryFin1 ℝ (Vec n) (Vec n →L[ℝ] ℝ))
  have hJ (f : Vec n → ℝ) (x : Vec n) :
      J (iteratedFDeriv ℝ 2 f x) = fderiv ℝ (fderiv ℝ f) x := by
    change J (iteratedFDeriv ℝ (1 + 1) f x) = _
    rw [iteratedFDeriv_succ_eq_comp_right]
    simp only [J, Function.comp_apply, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply]
    apply ContinuousLinearMap.ext
    intro y
    simp only [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply, Fin.snoc_zero]
  have hhalf : r / 2 < r := by linarith
  have hsub : ball c (r / 2) ⊆ ball c r := ball_subset_ball hhalf.le
  obtain ⟨B, hBlim, hB⟩ := exists_tendstoUniformlyOn_derivative_of_uniform_holder hhalf
    (show 0 < (β : ℝ) by exact_mod_cast hβ) H.coe_nonneg hD
    (fun i x hx => (((hq i).fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)).contDiffAt
      (isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero |>.hasFDerivAt)
    (fun i x hx y hy => by
      rw [← hJ, ← hJ, ← J.map_sub, J.norm_map, ← dist_eq_norm, ← dist_eq_norm]
      exact (hH (s i) (hspos i) (hsle i)).dist_le (ball_subset_closedBall hy)
        (ball_subset_closedBall hx))
  have hBcont : ContinuousOn B (ball c (r / 2)) := hBlim.continuousOn
    ((Eventually.of_forall fun i => (((hq i).fderiv_of_isOpen isOpen_ball (m := 1)
      (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).mono hsub).frequently)
  have hDdiff : ContDiffOn ℝ 1 D (ball c (r / 2)) := by
    refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball (n := 0)).mpr
      ⟨fun x hx => (hB x hx).differentiableAt.differentiableWithinAt, by norm_num, ?_⟩
    exact contDiffOn_zero.mpr (hBcont.congr fun x hx => (hB x hx).fderiv)
  have hfirstEq (x : Vec n) (hx : x ∈ ball c (r / 2)) :
      fderiv ℝ (chartPartial k z) x = D x := (hfirst x (hsub hx)).fderiv
  refine ⟨(contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball (n := 1)).mpr
    ⟨fun x hx => (hfirst x (hsub hx)).differentiableAt.differentiableWithinAt,
      by norm_num, hDdiff.congr hfirstEq⟩, ?_⟩
  apply HolderOnWith.of_tendsto (l := atTop) (u := fun i => iteratedFDeriv ℝ 2 (q i))
  · intro x hx
    have heq : fderiv ℝ (fderiv ℝ (chartPartial k z)) x = B x := by
      have hnear : fderiv ℝ (chartPartial k z) =ᶠ[𝓝 x] D :=
        (eventually_of_mem (isOpen_ball.mem_nhds hx) hfirstEq)
      exact (hnear.fderiv_eq (𝕜 := ℝ)).trans (hB x hx).fderiv
    have hp : Tendsto (fun i => J.symm (fderiv ℝ (fderiv ℝ (q i)) x)) atTop
        (𝓝 (J.symm (B x))) :=
      J.symm.continuous.continuousAt.tendsto.comp (hBlim.tendsto_at hx)
    simpa only [← heq, ← hJ, LinearIsometryEquiv.symm_apply_apply] using hp
  · exact Eventually.of_forall fun i =>
      (hH (s i) (hspos i) (hsle i)).mono (hsub.trans ball_subset_closedBall)

end Schauder.Analyticity
