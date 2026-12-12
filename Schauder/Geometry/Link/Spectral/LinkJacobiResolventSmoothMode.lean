import Schauder.Geometry.Link.Spectral.LinkJacobiResolventCore
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartPairing

/-! A smooth representative of a weak eigensection satisfies the pointwise equation. -/

namespace Schauder

open Set Metric MeasureTheory
open scoped InnerProductSpace Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem satisfies_link_eigen_equation_of_smooth_weak_jacobi_mode
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift κ : ℝ)
    (U : SmoothNormalSection A)
    (hweak : ∀ w : shiftedJacobiSmoothCore A hsphere shift,
      ⟪smoothLinkSobolev A hsphere 0 U, shiftedJacobiCoreImage A hsphere shift w⟫_ℝ =
        κ * ⟪smoothLinkSobolev A hsphere 0 U,
          lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ) :
    satisfies_link_eigen_equation A (κ - shift) U := by
  obtain ⟨V, hV⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift U
  let X := smoothLinkSobolev A hsphere 0 U
  let Y := smoothLinkSobolev A hsphere 0 V
  have hpair (W : SmoothNormalSection A) : ⟪Y, smoothLinkSobolev A hsphere 0 W⟫_ℝ =
      κ * ⟪X, smoothLinkSobolev A hsphere 0 W⟫_ℝ := by
    obtain ⟨Z, hZ⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift W
    let w : shiftedJacobiSmoothCore A hsphere shift :=
      ⟨(smoothLinkSobolev A hsphere 1 W, smoothLinkSobolev A hsphere 0 Z), W, Z, hZ, rfl⟩
    have hw := hweak w
    rw [shiftedJacobiCoreDomain_apply, shiftedJacobiCoreImage_apply] at hw
    dsimp only [w] at hw
    rw [lowerLinkSobolevCLM_smoothLinkSobolev] at hw
    have heq := A.integral_inner_shiftedJacobi_eq hsphere shift U W V Z hV hZ
    rw [← inner_smoothLinkSobolev_zero A hsphere V W,
      ← inner_smoothLinkSobolev_zero A hsphere U Z] at heq
    change ⟪Y, smoothLinkSobolev A hsphere 0 W⟫_ℝ =
      ⟪X, smoothLinkSobolev A hsphere 0 Z⟫_ℝ at heq
    exact heq.trans hw
  have hXY (x : LinkSobolev A 0) : ⟪Y - κ • X, x⟫_ℝ = 0 := by
    refine (denseRange_smoothLinkSobolev A hsphere 0).induction_on x
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun W => ?_
    rw [inner_sub_left]
    exact sub_eq_zero.mpr ((hpair W).trans (real_inner_smul_left X (smoothLinkSobolev A hsphere 0 W) κ).symm)
  have hjet : Y = κ • X := sub_eq_zero.mp <| inner_self_eq_zero.mp (hXY (Y - κ • X))
  intro i p
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    ((A.param i).open_source.mem_nhds p.property)
  let Ω := ball p.val r
  have hΩ : IsOpen Ω := isOpen_ball
  have hc : IsCompact (closure Ω) :=
    (isCompact_closedBall p.val r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hsource : closure Ω ⊆ (A.param i).source := closure_ball_subset_closedBall.trans hball
  obtain ⟨P, hP, _⟩ := A.exists_linkSobolev_zero_chartPairing hsphere i Ω hΩ hc hsource
  have hpjet : P Y = κ • P X := by rw [hjet, map_smul]
  have hfield : (fun q => (V.val (A.param i q)).val) =ᵐ[(volume : Measure (Vec l)).restrict Ω]
      (fun q => κ • (U.val (A.param i q)).val) := by
    filter_upwards [hP U, hP V, Lp.coeFn_smul κ (P X)] with q hUq hVq hsmul
    change P X q = _ at hUq
    change P Y q = _ at hVq
    rw [← hVq, hpjet, hsmul, Pi.smul_apply, hUq]
  have hVp : (V.val (A.param i p.val)).val = κ • (U.val (A.param i p.val)).val :=
    Measure.eqOn_of_ae_eq hfield ((V.property i 0).continuousOn.mono (subset_closure.trans hsource))
      (((U.property i 0).continuousOn.mono (subset_closure.trans hsource)).const_smul κ)
      (hΩ.interior_eq.symm ▸ subset_closure) (mem_ball_self hr)
  have h := hV i p
  rw [hVp] at h
  change -linkJacobiAt A U i p = (κ - shift) • (U.val (A.param i p.val)).val
  rw [sub_smul, h, sub_sub_cancel_left]

end Schauder
