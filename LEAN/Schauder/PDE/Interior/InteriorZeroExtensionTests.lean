import Schauder.PDE.Interior.InteriorWeakDivergenceAECongruence
import Schauder.PDE.Interior.WeakDivergenceCutoffIdentity
import Schauder.Analysis.Calculus.CutoffLaplacianProduct

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff

/-- The unit-ball weak equation gives whole-space tests for the zero extensions. -/
theorem weakDivergence_zeroExtension_global_tests
    {n m : ℕ} {w : Vec n → Vec m} {A : Fin n → Vec n → Vec m}
    (hw₀ : ∀ x ∉ Metric.ball 0 1, w x = 0)
    (hweak : UnitBallWeakDivergence w A)
    (hV : ∀ i, Integrable ((Metric.ball (0 : Vec n) 1).indicator (A i))) :
    let Ω : Set (Vec n) := Metric.ball 0 1
    let V (i : Fin n) : Vec n → Vec m := Ω.indicator (A i)
    let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
    let D (f : Vec n → ℝ) (i : Fin n) (y : Vec n) := fderiv ℝ f y (e i)
    let Δ (f : Vec n → ℝ) (y : Vec n) :=
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) y (e i) (e i)
    ∀ ψ : Vec n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ y, Δ ψ y • w y) = -(∫ y, ∑ i : Fin n, D ψ i y • V i y) := by
  intro Ω V e D Δ ψ hψ hψc hψΩ
  have hΩ : MeasurableSet Ω := Metric.isOpen_ball.measurableSet
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by decide)
  have hgrad : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ₂.fderiv_right (by norm_num)
  have h_eval (i : Fin n) (y : Vec n) :
      fderiv ℝ (D ψ i) y (e i) = fderiv ℝ (fderiv ℝ ψ) y (e i) (e i) := by
    have hc : HasFDerivAt (fun _ : Vec n => e i) (0 : Vec n →L[ℝ] Vec n) y := by
      apply hasFDerivAt_const
    have h := ((hgrad.differentiable one_ne_zero y).hasFDerivAt).clm_apply hc
    change fderiv ℝ (fun z : Vec n => fderiv ℝ ψ z (e i)) y (e i) = _
    simp [h.fderiv]

  have hlocal := hweak ψ hψ hψc hψΩ
  change (∫ y in Ω, (∑ i : Fin n, fderiv ℝ (D ψ i) y (e i)) • w y) =
    -∑ i : Fin n, ∫ y in Ω, D ψ i y • A i y at hlocal
  have htest : (∫ y in Ω, Δ ψ y • w y) =
      -∑ i : Fin n, ∫ y in Ω, D ψ i y • A i y := by
    simpa only [Δ, h_eval] using hlocal

  have hleft : (∫ y in Ω, Δ ψ y • w y) = ∫ y, Δ ψ y • w y := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    rw [hw₀ y hy, smul_zero]
  have hright (i : Fin n) :
      (∫ y in Ω, D ψ i y • A i y) = ∫ y, D ψ i y • V i y := by
    calc
      (∫ y in Ω, D ψ i y • A i y) = ∫ y in Ω, D ψ i y • V i y := by
        apply setIntegral_congr_fun hΩ
        intro y hy
        have hVi : V i y = A i y := Set.indicator_of_mem hy (A i)
        change D ψ i y • A i y = D ψ i y • V i y
        rw [hVi]
      _ = _ := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        have hVi : V i y = 0 := Set.indicator_of_notMem hy (A i)
        rw [hVi, smul_zero]

  have hcol (i : Fin n) : Integrable (fun y => D ψ i y • V i y) := by
    have hd : ContDiff ℝ 1 (D ψ i) := hgrad.clm_apply contDiff_const
    exact (hV i).locallyIntegrable.integrable_smul_left_of_hasCompactSupport
      hd.continuous (hψc.fderiv_apply ℝ (e i))
  have hsum : (∫ y, ∑ i : Fin n, D ψ i y • V i y) =
      ∑ i : Fin n, ∫ y, D ψ i y • V i y :=
    integral_finsetSum Finset.univ (fun i _ => hcol i)
  calc
    (∫ y, Δ ψ y • w y) = ∫ y in Ω, Δ ψ y • w y := hleft.symm
    _ = -∑ i : Fin n, ∫ y in Ω, D ψ i y • A i y := htest
    _ = -(∫ y, ∑ i : Fin n, D ψ i y • V i y) := by
      simp_rw [hright]
      rw [hsum]

end Schauder
