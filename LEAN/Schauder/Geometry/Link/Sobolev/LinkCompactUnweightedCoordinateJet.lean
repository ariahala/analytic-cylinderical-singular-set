import Schauder.Geometry.Link.Jets.LinkCompactChartJetFrameBound
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open scoped BigOperators InnerProductSpace

theorem LinkAtlas.exists_norm_linkChartJet_le_weightedJet_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsource : K ⊆ (A.param i).source)
    (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : SmoothNormalSection A) (p : Vec l),
        p ∈ K → p ∈ A.integrationCell i → ∀ I : Fin j → Fin l,
          ‖linkChartJet (A.param i) u.val j p I‖ ≤ C *
            Real.sqrt (∑ a : Fin j → Fin d,
              ‖weightedJetComponent A (s := j) u ⟨⟨j, Nat.lt_succ_self j⟩, (i, a)⟩ p‖ ^ 2) := by
  by_cases hne : K.Nonempty
  swap
  · refine ⟨0, le_rfl, ?_⟩
    intro u p hp
    exact (hne ⟨p, hp⟩).elim
  let w (p : Vec l) := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
  have hw_pos (p : Vec l) (hp : p ∈ K) : 0 < w p :=
    A.chartJetWeight_pos (hsource hp)
  have hw_cont : ContinuousOn w K := by
    intro p hp
    let f (q : Vec l) := ((A.param i) q).val
    have hf : ContDiffAt ℝ 1 f p :=
      (A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds (hsource hp))
    have hD : ContinuousAt (fderiv ℝ f) p := by
      first
      | exact hf.continuousAt_fderiv (by norm_num)
      | exact hf.continuousAt_fderiv
      | exact (hf.fderiv_right (m := 0) (by norm_num)).continuousAt
    have hvec (a : Fin l) :
        ContinuousAt (fun q => linkChartVector (A.param i) a q) p := by
      change ContinuousAt (fun q => fderiv ℝ f q (EuclideanSpace.single a 1)) p
      exact hD.clm_apply continuousAt_const
    have hentry (a b : Fin l) :
        ContinuousAt (fun q => linkChartMetric (A.param i) q a b) p := by
      change ContinuousAt (fun q =>
        ⟪linkChartVector (A.param i) a q, linkChartVector (A.param i) b q⟫_ℝ) p
      exact (hvec a).inner (hvec b)
    have hmetric : ContinuousAt (fun q => linkChartMetric (A.param i) q) p :=
      continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => hentry a b
    have hdet : ContinuousAt (fun q => (linkChartMetric (A.param i) q).det) p := by
      first
      | exact Matrix.continuous_det.continuousAt.comp hmetric
      | exact hmetric.matrix_det
      | exact hmetric.det
      | fun_prop
      | classical
        simp only [Matrix.det_apply]
        fun_prop
    exact (Real.continuous_sqrt.continuousAt.comp
      (Real.continuous_sqrt.continuousAt.comp hdet)).continuousWithinAt
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hw_cont
  have hw₀ : 0 < w p₀ := hw_pos p₀ hp₀
  obtain ⟨C, hC, hframe⟩ := A.exists_norm_linkChartJet_le_frameNorm_on_compact
    i j K hK hsource
  have hC' : 0 ≤ C / w p₀ := div_nonneg hC hw₀.le
  refine ⟨C / w p₀, hC', ?_⟩
  intro u p hp hcell I
  have hw_le : w p₀ ≤ w p := by
    first
    | exact hmin hp
    | exact hmin p hp
  have hcomponent (a : Fin j → Fin d) :
      weightedJetComponent A (s := j) u ⟨⟨j, Nat.lt_succ_self j⟩, (i, a)⟩ p =
        w p • linkFrameJet (A.param i) u.val j a p := by
    change (A.integrationCell i).indicator
      (fun q => w q • linkFrameJet (A.param i) u.val j a q) p = _
    rw [Set.indicator_of_mem hcell]
  have hsum :
      Real.sqrt (∑ a : Fin j → Fin d,
        ‖weightedJetComponent A (s := j) u ⟨⟨j, Nat.lt_succ_self j⟩, (i, a)⟩ p‖ ^ 2) =
        w p * Real.sqrt (∑ a : Fin j → Fin d, ‖linkFrameJet (A.param i) u.val j a p‖ ^ 2) := by
    calc
      _ = Real.sqrt (w p ^ 2 *
          ∑ a : Fin j → Fin d, ‖linkFrameJet (A.param i) u.val j a p‖ ^ 2) := by
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        rw [hcomponent a, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hw_pos p hp).le,
          mul_pow]
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg (w p)), Real.sqrt_sq (hw_pos p hp).le]
  rw [hsum, ← mul_assoc]
  refine (hframe u p hp I).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc
    C = C / w p₀ * w p₀ := (div_mul_cancel₀ C (ne_of_gt hw₀)).symm
    _ ≤ C / w p₀ * w p := mul_le_mul_of_nonneg_left hw_le hC'

end Schauder
