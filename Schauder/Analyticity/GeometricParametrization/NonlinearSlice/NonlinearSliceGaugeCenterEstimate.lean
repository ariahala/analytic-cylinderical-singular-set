import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersection

/-! # The zero-trial displacement estimate for the annular slice -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff NNReal Topology

/-- An invertible linear approximation controls the displacement of any
perturbed zero by the value of its perturbation at that zero. -/
theorem dist_le_perturbation_of_approximatesLinearOn
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {L : X ≃L[ℝ] Y} {S : Set X} {c : ℝ≥0}
    (hF : ApproximatesLinearOn F (L : X →L[ℝ] Y) S c)
    (hc : c < ‖(L.symm : Y →L[ℝ] X)‖₊⁻¹)
    {model root : X} (hm : model ∈ S) (hx : root ∈ S)
    (hmodel : F model = 0) {e : Y} (hroot : F root + e = 0) :
    dist root model ≤ (↑((‖(L.symm : Y →L[ℝ] X)‖₊⁻¹ - c)⁻¹) : ℝ) * ‖e‖ := by
  have h := (hF.antilipschitzWith (Or.inr hc)).le_mul_dist
    (⟨root, hx⟩ : S) (⟨model, hm⟩ : S)
  change dist root model ≤ (↑((‖(L.symm : Y →L[ℝ] X)‖₊⁻¹ - c)⁻¹) : ℝ) *
    dist (F root) (F model) at h
  have hneg : F root = -e := eq_neg_of_add_eq_zero_left hroot
  simpa only [hneg, hmodel, dist_zero_right, norm_neg] using h

variable {l d n : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 75000 in
/-- On one fixed chart neighborhood, the zero-trial intersection shifts
from the moving model point by at most a fixed multiple of the horizontal
perturbation at the root. The same bound holds for the physical normal
displacement. The neighborhood and constant precede the perturbation. -/
theorem exists_unitAnnulusChart_centerDisplacementEstimate
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) :
    let X := UnitAnnulusSliceUnknowns A i p₀
    let z₀ : X := (r₀, p₀, 0)
    ∃ (R C : ℝ), 0 < R ∧ 0 < C ∧
      ∀ (r : ℝ) (p : Vec l), ((r, p, 0) : X) ∈ ball z₀ R →
        ∀ z ∈ ball z₀ R, ∀ e : Vec d,
          z.1 • (A.param i z.2.1).val -
            unitAnnulusBaseNormalCoordinates A i p₀ p z.2.2.val -
            r • (A.param i p).val + e = 0 →
          dist z ((r, p, 0) : X) ≤ C * ‖e‖ ∧
            ‖unitAnnulusBaseNormalCoordinates A i p₀ p z.2.2.val‖ ≤ C * ‖e‖ := by
  let N := ↥(sphericalNormalFiber Γ (A.param i p₀))
  let X := UnitAnnulusSliceUnknowns A i p₀
  let z₀ : X := (r₀, p₀, 0)
  let _ : NormedAddCommGroup N := Submodule.normedAddCommGroup (sphericalNormalFiber Γ (A.param i p₀))
  let _ : NormedSpace ℝ N := Submodule.normedSpace (sphericalNormalFiber Γ (A.param i p₀))
  let _ : CompleteSpace N := FiniteDimensional.completeSpace ℝ N
  let _ : NormedAddCommGroup X := Prod.normedAddCommGroup
  let _ : NormedSpace ℝ X := Prod.normedSpace
  obtain ⟨V, hV, hpV, _, hQ, hFiber⟩ :=
    exists_unitAnnulusBaseNormalCoordinates A i p₀ hsphere hp₀
  let W : Set (Vec l × X) := V ×ˢ ((univ : Set ℝ) ×ˢ ((A.param i).source ×ˢ (univ : Set N)))
  have hW : IsOpen W := hV.prod (isOpen_univ.prod ((A.param i).open_source.prod isOpen_univ))
  have hcenter : (p₀, z₀) ∈ W := ⟨hpV, mem_univ _, hp₀, mem_univ _⟩
  let H (w : Vec l × X) : Vec d :=
    w.2.1 • (A.param i w.2.2.1).val -
      unitAnnulusBaseNormalCoordinates A i p₀ w.1 w.2.2.2.val
  have hH (w : Vec l × X) (hw : w ∈ W) : ContDiffAt ℝ ∞ H w := by
    have hX : ContDiffAt ℝ ∞ (Prod.snd : Vec l × X → X) w := contDiffAt_snd
    have hQw := ((hQ _ hw.1).contDiffAt (hV.mem_nhds hw.1)).comp w contDiffAt_fst
    have hν : ContDiffAt ℝ ∞ (fun v : N => v.val) w.2.2.2 :=
      (Submodule.subtypeL (sphericalNormalFiber Γ (A.param i p₀))).contDiff.contDiffAt
    have hq : ContDiffOn ℝ ∞ (fun q => (A.param i q).val) (A.param i).source :=
      contDiffOn_infty.mpr (fun m => A.smooth_param i m)
    have hqw := ((hq _ hw.2.2.1).contDiffAt
      ((A.param i).open_source.mem_nhds hw.2.2.1)).comp w hX.snd.fst
    exact (hX.fst.smul hqw).sub (hQw.clm_apply (hν.comp w hX.snd.snd))
  let J := unitAnnulusModelIntersectionL A i p₀ r₀
  have hJ := unitAnnulusModelIntersectionL_bijective A hsphere hp₀ hr₀
  let L : X ≃L[ℝ] Vec d :=
    ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hJ.1) (LinearMap.range_eq_top.mpr hJ.2)
  let D (w : Vec l × X) := (fderiv ℝ H w).comp (inr ℝ (Vec l) X)
  have hD (p : Vec l) (z : X) (hw : (p,z) ∈ W) :
      HasFDerivAt (fun x : X => H (p,x)) (D (p,z)) z :=
    (((hH (p,z) hw).differentiableAt (by simp)).hasFDerivAt).comp z
      (hasFDerivAt_prodMk_right p z)
  have hD₀ : D (p₀, z₀) = (L : X →L[ℝ] Vec d) := by
    have h := hD p₀ z₀ hcenter
    have heq : (fun z : X => H (p₀, z)) =
        fun z : X => z.1 • (A.param i z.2.1).val - z.2.2.val := by
      funext z
      simp only [H, unitAnnulusBaseNormalCoordinates_self, one_apply_eq_self]
    rw [heq] at h
    exact h.fderiv.symm.trans (hasFDerivAt_unitAnnulusModelIntersection A hp₀ r₀).fderiv
  obtain ⟨c, hcPos, hc, _⟩ := exists_positive_intersectionOperatorTolerance L
  have hDC : ContinuousAt D (p₀,z₀) :=
    ((hH (p₀,z₀) hcenter).continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have hDnear : {w | ‖D w - (L : X →L[ℝ] Vec d)‖ < (c : ℝ)} ∈ 𝓝 (p₀,z₀) := by
    have hc₀ : (0 : ℝ) < c := NNReal.coe_pos.mpr hcPos
    apply (hDC.sub continuousAt_const).norm.tendsto.eventually_lt_const
    change ‖D (p₀,z₀) - (L : X →L[ℝ] Vec d)‖ < (c : ℝ)
    simpa only [hD₀, sub_self, norm_zero] using hc₀
  obtain ⟨R, hR, hBall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hW.mem_nhds hcenter) hDnear)
  let C : ℝ≥0 := (‖(L.symm : Vec d →L[ℝ] X)‖₊⁻¹ - c)⁻¹
  have hC : 0 < C := inv_pos.mpr (tsub_pos_of_lt hc)
  refine ⟨R, (C : ℝ), hR, NNReal.coe_pos.mpr hC, ?_⟩
  intro r p hmodel z hz e hroot
  let model : X := (r,p,0)
  have hp : dist p p₀ < R := by
    have hh := Metric.mem_ball.mp hmodel
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hh
    exact hh.2.1
  have hCtx (x : X) (hx : x ∈ ball z₀ R) :
      (p,x) ∈ W ∧ ‖D (p,x) - (L : X →L[ℝ] Vec d)‖ < (c : ℝ) :=
    hBall (show (p,x) ∈ ball (p₀,z₀) R by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hp, mem_ball.mp hx⟩)
  let F (x : X) := H (p,x) - r • (A.param i p).val
  have hzero : F model = 0 := by simp [F, H, model]
  have hF (x : X) (hx : x ∈ ball z₀ R) :
      HasFDerivAt F (D (p,x)) x := (hD p x (hCtx x hx).1).sub_const _
  have hApprox : ApproximatesLinearOn F (L : X →L[ℝ] Vec d) (ball z₀ R) c := by
    let g (x : X) := F x - L x
    have hg (x : X) (hx : x ∈ ball z₀ R) : HasFDerivAt g
        (D (p,x) - (L : X →L[ℝ] Vec d)) x :=
      (hF x hx).sub (L : X →L[ℝ] Vec d).hasFDerivAt
    have hLip : LipschitzOnWith c g (ball z₀ R) := by
      apply (convex_ball z₀ R).lipschitzOnWith_of_nnNorm_fderiv_le (𝕜 := ℝ)
      · exact fun x hx => (hg x hx).differentiableAt
      · intro x hx
        rw [(hg x hx).fderiv]
        exact_mod_cast (hCtx x hx).2.le
    exact hLip.approximatesLinearOn
  have hdist : dist z model ≤ (C : ℝ) * ‖e‖ :=
    dist_le_perturbation_of_approximatesLinearOn hApprox hc hmodel hz hzero hroot
  obtain ⟨E, hE⟩ := hFiber p (hCtx model hmodel).1.1
  have hnorm : ‖unitAnnulusBaseNormalCoordinates A i p₀ p z.2.2.val‖ = ‖z.2.2‖ := by
    rw [← hE z.2.2]
    exact E.norm_map z.2.2
  refine ⟨hdist, ?_⟩
  rw [hnorm]
  apply le_trans _ hdist
  rw [show dist z model = max (dist z.1 r) (max (dist z.2.1 p) ‖z.2.2‖) by
    simp only [model, Prod.dist_eq, dist_zero_right]]
  exact (le_max_right _ _).trans (le_max_right _ _)

end Schauder.Analyticity
