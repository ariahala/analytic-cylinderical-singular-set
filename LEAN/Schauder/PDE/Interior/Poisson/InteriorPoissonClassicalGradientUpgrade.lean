import Schauder.PDE.Interior.Poisson.InteriorPoissonDirectionalSchauder
import Schauder.PDE.Interior.Poisson.PoissonOrthonormalColumnAssembly
import Schauder.PDE.Interior.Poisson.PoissonHessianColumnNorms

namespace Schauder

open MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff NNReal

/-- A `C¹` weak Poisson solution on the unit ball is `C²` on the half-ball,
with interior Hessian bounds independent of the target dimension. -/
theorem interior_poisson_schauder_of_c1_weak_solution
    (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (u F : Vec n → Vec m) (M N H : ℝ≥0),
      let B : Set (Vec n) := Metric.ball 0 1
      let B' : Set (Vec n) := Metric.ball 0 (1 / 2)
      let b : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      let D₂u := fderiv ℝ (fderiv ℝ u)
      ContDiffOn ℝ 1 u B →
      (∀ x ∈ B, ‖fderiv ℝ u x‖ ≤ (M : ℝ)) →
      (∀ x ∈ B, ‖F x‖ ≤ (N : ℝ)) →
      HolderOnWith H α F B →
      (∀ ψ : Vec n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
        (∫ x in B, (∑ j : Fin n,
          fderiv ℝ (fun z => fderiv ℝ ψ z (b j)) x (b j)) • u x ∂volume) =
          ∫ x in B, ψ x • F x ∂volume) →
      ContDiffOn ℝ 2 u B' ∧
        (∀ x ∈ B', ‖D₂u x‖ ≤ (↑(C * (M + N + H)) : ℝ)) ∧
        HolderOnWith (C * (M + N + H)) α D₂u B' := by
  obtain ⟨Cdir, hdir⟩ := interior_poisson_directional_schauder_of_contDiffOn n α hα hα₁
  refine ⟨(Fintype.card (Fin n) : ℝ≥0) * Cdir, ?_⟩
  intro m u F M N H B B' b D₂u hu hM hN hH hPoisson
  have hopen : IsOpen B' := Metric.isOpen_ball
  have hsub : B' ⊆ B := by
    intro x hx
    exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans (by norm_num))

  let G := fderiv ℝ u
  let w (i : Fin n) (x : Vec n) := G x (b i)
  let D (i : Fin n) := fderiv ℝ (w i)
  let A := Cdir * (M + N + H)
  have hcol (i : Fin n) :
      ContDiffOn ℝ 1 (w i) B' ∧
        (∀ x ∈ B', ‖D i x‖ ≤ (A : ℝ)) ∧
        HolderOnWith A α (D i) B' :=
    hdir m u F M N H hu hM hN hH hPoisson i
  have hD (i : Fin n) (x : Vec n) (hx : x ∈ B') :
      HasFDerivAt (fun y => G y (b i)) (D i x) x :=
    (((hcol i).1.differentiableOn one_ne_zero x hx).differentiableAt
      (hopen.mem_nhds hx)).hasFDerivAt
  have hGC1 : ContDiffOn ℝ 1 G B' :=
    (contDiffOn_clm_of_orthonormal_column_derivatives b B' hopen G D α A A hα
      hD (fun i => (hcol i).2.1) (fun i => (hcol i).2.2)).1
  have hC2 : ContDiffOn ℝ (1 + 1) u B' :=
    (contDiffOn_succ_iff_fderiv_of_isOpen hopen).2
      ⟨(hu.differentiableOn one_ne_zero).mono hsub, by simp, hGC1⟩

  have hflip (i : Fin n) (x : Vec n) (hx : x ∈ B') :
      (D₂u x).flip (b i) = D i x := by
    have hGx : DifferentiableAt ℝ G x :=
      (hGC1.differentiableOn one_ne_zero x hx).differentiableAt (hopen.mem_nhds hx)
    let L := ContinuousLinearMap.apply ℝ (Vec m) (b i)
    have hL : L.comp (D₂u x) = (D₂u x).flip (b i) := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    have heval : HasFDerivAt (w i) ((D₂u x).flip (b i)) x := by
      rw [← hL]
      exact L.hasFDerivAt.comp x hGx.hasFDerivAt
    exact heval.fderiv.symm

  have hnormCol (i : Fin n) (x : Vec n) (hx : x ∈ B') :
      ‖(D₂u x).flip (b i)‖ ≤ (A : ℝ) := by
    rw [hflip i x hx]
    exact (hcol i).2.1 x hx
  have hholdCol (i : Fin n) : HolderOnWith A α (fun x => (D₂u x).flip (b i)) B' := by
    intro x hx y hy
    change edist ((D₂u x).flip (b i)) ((D₂u y).flip (b i)) ≤ _
    rw [hflip i x hx, hflip i y hy]
    exact (hcol i).2.2 x hx y hy
  obtain ⟨hnorm, hhold⟩ :=
    poisson_hessian_norm_and_holder_of_column_bounds b D₂u B' α A A hnormCol hholdCol
  refine ⟨by simpa only [one_add_one_eq_two] using hC2, ?_, ?_⟩
  · intro x hx
    simpa only [A, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc] using hnorm x hx
  · simpa only [A, mul_assoc] using hhold

end Schauder
