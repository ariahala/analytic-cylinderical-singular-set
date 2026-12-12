import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartVectorSchauder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryLinearForcing
import Schauder.Geometry.Link.Charts.LinkCompactInverseMetricEllipticity

/-! # Interior Schauder estimate for the smooth shifted Jacobi equation -/

namespace Schauder.Analyticity

open Metric Set
open scoped BigOperators NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 600000 in
/-- On nested balls in a fixed reference chart, the shifted Jacobi equation
controls the ambient Hessian Hölder seminorm of a smooth normal solution by
the datum's Hölder seminorm and supremum bounds on the solution's first three
jets. The constant depends only on the chart, exponent, balls, and shift. -/
theorem exists_holderOnWith_hessian_of_smooth_shiftedJacobi_chart (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (shift : ℝ)
    (c : Vec l) {r R : ℝ} (hrR : r < R) (hsource : closedBall c R ⊆ (A.param i).source)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (U F : SmoothNormalSection A) {M N : ℝ≥0},
      (∀ (j : Fin A.count) (p : (A.param j).source),
        linkJacobiAt A U j p + shift • (U.val (A.param j p.val)).val =
          (F.val (A.param j p.val)).val) →
      let u (x : Vec l) := (U.val (A.param i x)).val
      let f (x : Vec l) := (F.val (A.param i x)).val
      (∀ x ∈ closedBall c R, ‖u x‖ ≤ N) →
      (∀ x ∈ closedBall c R, ‖fderiv ℝ u x‖ ≤ N) →
      (∀ x ∈ closedBall c R, ‖iteratedFDeriv ℝ 2 u x‖ ≤ N) →
      HolderOnWith M α f (closedBall c R) →
      HolderOnWith (C * (M + N)) α (iteratedFDeriv ℝ 2 u) (closedBall c r) := by
  cases l with
  | zero =>
    refine ⟨0, ?_⟩
    intro U F M N hEquation u f h0 h1 h2 hf
    have hpoint : (closedBall c r).Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
    exact Set.Subsingleton.holderOnWith hpoint _ _ _
  | succ n =>
    let a (x : Vec (n + 1)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      (linkChartMetric (A.param i) x)⁻¹
    have hr : closedBall c r ⊆ ball c R := closedBall_subset_ball hrR
    have hRc : IsCompact (closedBall c R) := isCompact_closedBall _ _
    have hRconv : Convex ℝ (closedBall c R) := convex_closedBall _ _
    have hA₁ (j k : Fin (n + 1)) : ContDiffOn ℝ 1 (fun x => a x j k) (closedBall c R) :=
      fun x hx => (A.contDiffAt_chartMetric_inv (hsource hx) 1 j k).contDiffWithinAt
    choose L hL using fun j k => (hA₁ j k).exists_holderOnWith hRconv hRc hα₁.le
    let L₀ : ℝ≥0 := ∑ j, ∑ k, L j k
    have hA (x : Vec (n + 1)) (hx : x ∈ closedBall c r) :
        ∃ s > 0, ∃ Lx : ℝ≥0, ∀ j k, HolderOnWith Lx α (fun y => a y j k) (ball x s) := by
      let s := R - dist x c
      have hs : 0 < s := sub_pos.mpr (mem_ball.mp (hr hx))
      refine ⟨s, hs, L₀, fun j k => ((hL j k).mono ?_).mono_const ?_⟩
      · intro y hy
        apply mem_closedBall.mpr
        have h := mem_ball.mp hy
        dsimp only [s] at h
        exact (dist_triangle y x c).trans (by linarith)
      · exact (Finset.single_le_sum (fun _ _ => bot_le) (Finset.mem_univ k)).trans
          (Finset.single_le_sum (f := fun t => ∑ b, L t b) (fun _ _ => bot_le) (Finset.mem_univ j))
    obtain ⟨ellipticity, hEllipticity, hEll⟩ :=
      A.exists_pos_le_inverse_chartMetric_on_compact i hRc hsource
    have hell (x : Vec (n + 1)) (hx : x ∈ closedBall c r) :
        ∃ lam : ℝ, 0 < lam ∧ ∀ ξ : Vec (n + 1), lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := by
      refine ⟨ellipticity, hEllipticity, fun ξ => ?_⟩
      simpa only [a, Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec,
        Finset.mul_sum, mul_assoc] using hEll x (ball_subset_closedBall (hr hx)) ξ
    obtain ⟨D, hD⟩ := exists_holderOnWith_iteratedFDeriv_two_vec_of_scalar_principal
      (d := d) hα hα₁ isOpen_ball (isCompact_closedBall _ _) hr (a := a) hA hell
    obtain ⟨B, hB⟩ := exists_holderOnWith_shiftedJacobiPrincipalChartForcing A hsphere i shift
      hRconv hRc hsource hα₁.le
    refine ⟨D * (B + 1), ?_⟩
    intro U F M N hEquation u f h0 h1 h2 hf
    have hΩSource : ball c R ⊆ (A.param i).source := ball_subset_closedBall.trans hsource
    have hu : ContDiffOn ℝ 2 u (A.param i).source := U.property i 2
    have hHessian : ContDiffOn ℝ 1 (iteratedFDeriv ℝ 2 u) (closedBall c R) := by
      intro x hx
      have huAt : ContDiffAt ℝ 3 u x :=
        (U.property i 3).contDiffAt ((A.param i).open_source.mem_nhds (hsource hx))
      exact (huAt.iteratedFDeriv_right (i := 2) (m := 1) (by decide)).contDiffWithinAt
    obtain ⟨H, hH⟩ := hHessian.exists_holderOnWith hRconv hRc hα₁.le
    have hprincipal (j : Fin d) : HolderOnWith (M + B * N) α (fun x => ∑ b, ∑ k,
        a x b k • fderiv ℝ (fderiv ℝ (fun y => u y j)) x
          (EuclideanSpace.single b 1) (EuclideanSpace.single k 1)) (ball c R) := by
      apply ((hB hu h0 h1 h2 hf j).mono ball_subset_closedBall).congr
      intro x hx
      exact (shiftedJacobi_scalar_chart_equation A hsphere shift U F hEquation i
        ⟨x, hΩSource hx⟩ j).symm
    have h := hD (hu.mono hΩSource)
      (fun x hx => h0 x (ball_subset_closedBall hx))
      (fun x hx => h1 x (ball_subset_closedBall hx))
      (fun x hx => h2 x (ball_subset_closedBall hx))
      (fun _ hsub _ => ⟨H, hH.mono (hsub.trans ball_subset_closedBall)⟩) hprincipal
    refine h.mono_const ?_
    have hB₁ : (1 : ℝ≥0) ≤ B + 1 := by
      simpa only [zero_add] using add_le_add (show 0 ≤ B from bot_le) (le_refl (1 : ℝ≥0))
    calc
      D * ((M + B * N) + N) = D * (M + (B + 1) * N) := by ring
      _ ≤ D * ((B + 1) * M + (B + 1) * N) := mul_le_mul_of_nonneg_left
        (add_le_add (le_mul_of_one_le_left bot_le hB₁) le_rfl) bot_le
      _ = (D * (B + 1)) * (M + N) := by ring

end

end Schauder.Analyticity
