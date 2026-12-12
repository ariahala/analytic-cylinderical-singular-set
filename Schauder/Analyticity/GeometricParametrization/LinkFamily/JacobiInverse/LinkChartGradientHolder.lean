import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartEllipticMatrix
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartGradientEnergy
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder

/-! # Interior Hölder regularity of the chart Hessian -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set TopologicalSpace
open scoped Gradient NNReal

noncomputable section

/-- A first chart derivative satisfying the differentiated weak equation has a
classical gradient of every Hölder exponent strictly between zero and one on
the smaller closed ball. The bound may depend on the solution and its data. -/
theorem exists_holderOnWith_gradient_chartPartial_of_weak_equation {n : ℕ}
    {a : Fin (n + 1) → Fin (n + 1) → Vec (n + 1) → ℝ} {z F : Vec (n + 1) → ℝ}
    {c : Vec (n + 1)} {r lam Λ : ℝ} (hr : 0 < r) (hlam : 0 < lam) (k : Fin (n + 1))
    (hz : ContDiffOn ℝ 2 z (ball c (3 * r)))
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) (ball c (3 * r)))
    (hF : ContDiffOn ℝ 1 F (ball c (3 * r)))
    (hb : ∀ x ∈ closedBall c r,
      (∀ ξ : Vec (n + 1), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, ξ i * a i j x * ξ j) ∧
      ∀ i j, |a i j x| ≤ Λ)
    (hweak : ∀ {φ : Vec (n + 1) → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ →
      tsupport φ ⊆ ball c (2 * r) →
      (∫ x in ball c (2 * r), ∑ i, ∑ j, a i j x * chartPartial j (chartPartial k z) x *
        chartPartial i φ x) =
      ∫ x in ball c (2 * r), F x * chartPartial k φ x + chartDerivativeSource a z k x * φ x)
    {β : ℝ≥0} (hβ : 0 < β) (hβ1 : β < 1) :
    ∃ H, HolderOnWith H β (∇ (chartPartial k z)) (closedBall c r) := by
  let Ω : Opens (Vec (n + 1)) := ⟨ball c (2 * r), isOpen_ball⟩
  have hcore : closedBall c (2 * r) ⊆ ball c (3 * r) := closedBall_subset_ball (by linarith only [hr])
  have hΩ : (Ω : Set (Vec (n + 1))) ⊆ closedBall c (2 * r) := ball_subset_closedBall
  have hinner : closedBall c r ⊆ (Ω : Set (Vec (n + 1))) := closedBall_subset_ball (by linarith only [hr])
  have hthick : thickening r (closedBall c r) ⊆ (Ω : Set (Vec (n + 1))) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
    exact mem_ball.mpr ((dist_triangle x y c).trans_lt
      ((add_lt_add_of_lt_of_le hxy (mem_closedBall.mp hy)).trans_eq (two_mul r).symm))
  obtain ⟨w, -, hw, hprecise⟩ := exists_chartPartial_H1_preciseGradient isOpen_ball hz Ω
    (isCompact_closedBall c (2 * r)) hΩ hcore k
  have hsource := continuousOn_chartDerivativeSource isOpen_ball ha hz k
  have hf : MemLp (chartDerivativeSource a z k) ⊤
      (volume.restrict (thickening r (closedBall c r))) :=
    (hsource.mono hcore).memLp_restrict_of_subset_isCompact (isCompact_closedBall c (2 * r))
      isOpen_thickening.measurableSet (hthick.trans hΩ) ⊤
  have henergy := energyFormH1_eq_of_integral_chart_differentiated k hw
    (hF.continuousOn.mono (hΩ.trans hcore)) (hsource.mono (hΩ.trans hcore)) hweak
  have hell := uniformlyEllipticOn_chartMatrix (a := a) hlam (fun x hx => (hb x hx).1)
    (fun x hx => (hb x hx).2)
  obtain ⟨Ka, haK⟩ := exists_holderOnWith_chartMatrix (a := a) (convex_closedBall c (2 * r))
    (isCompact_closedBall c (2 * r)) (fun i j => (ha i j).mono hcore)
  obtain ⟨KG, hGK⟩ := exists_holderOnWith_chartFlux (convex_closedBall c (2 * r))
    (isCompact_closedBall c (2 * r)) (hF.mono hcore) k
  obtain ⟨C, -, hC⟩ :=
    TauCeti.PDE.exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm_of_memLp
      (n := n) (q := ⊤) hβ hβ1 hβ1.le le_top (by simpa using hβ1.le)
      (lam := lam) (Lam := max lam (((n + 1 : ℕ) : ℝ) ^ 2 * Λ)) (M := (Ka : ℝ) * r ^ (1 : ℝ))
  have h := hC hell (haK.mono (hthick.trans hΩ)) (hGK.mono (hthick.trans hΩ))
    le_rfl hf henergy hr hthick
  exact ⟨_, fun x hx y hy =>
    hprecise (hinner hx) ▸ hprecise (hinner hy) ▸ h.edist_le hx hy⟩

end

end Schauder.Analyticity
