import Mathlib.MeasureTheory.Measure.OpenPos
import Schauder.PDE.Interior.Poisson.InteriorPoissonDirectionalWeakIdentity
import Schauder.PDE.Interior.InteriorWeakDivergenceSchauder

namespace Schauder

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff NNReal Topology

/-- The coordinate derivatives of a `C¹` weak Poisson solution satisfy the
interior `C¹,α` estimate with a constant independent of the target dimension. -/
theorem interior_poisson_directional_schauder_of_contDiffOn
    (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (u F : Vec n → Vec m) (M N H : ℝ≥0),
      let B₁ : Set (Vec n) := Metric.ball 0 1
      let Bhalf : Set (Vec n) := Metric.ball 0 (1 / 2)
      let b : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      ContDiffOn ℝ 1 u B₁ →
      (∀ x ∈ B₁, ‖fderiv ℝ u x‖ ≤ (M : ℝ)) →
      (∀ x ∈ B₁, ‖F x‖ ≤ (N : ℝ)) →
      HolderOnWith H α F B₁ →
      (∀ ψ : Vec n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B₁ →
        (∫ x in B₁, (∑ j : Fin n,
          fderiv ℝ (fun z => fderiv ℝ ψ z (b j)) x (b j)) • u x ∂volume) =
          ∫ x in B₁, ψ x • F x ∂volume) →
      ∀ i : Fin n,
        let w : Vec n → Vec m := fun x => fderiv ℝ u x (b i)
        ContDiffOn ℝ 1 w Bhalf ∧
          (∀ x ∈ Bhalf, ‖fderiv ℝ w x‖ ≤ (↑(C * (M + N + H)) : ℝ)) ∧
          HolderOnWith (C * (M + N + H)) α (fderiv ℝ w) Bhalf := by
  cases n with
  | zero =>
      refine ⟨0, ?_⟩
      intro m u F M N H B₁ Bhalf b hu hM hN hH hPoisson i
      exact Fin.elim0 i
  | succ d =>
      obtain ⟨C, hdiv⟩ :=
        interior_schauder_weak_divergence (d + 1) α (Nat.succ_pos d) hα hα₁
      refine ⟨C, ?_⟩
      intro m u F M N H B₁ Bhalf b hu hM hN hH hPoisson i w
      let Bmid : Set (Vec (d + 1)) := Metric.ball 0 (3 / 4)
      have hopen₁ : IsOpen B₁ := Metric.isOpen_ball
      have hopenmid : IsOpen Bmid := Metric.isOpen_ball
      have hhalfmid : Bhalf ⊆ Bmid := by
        intro x hx
        exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans (by norm_num))
      have hmid₁ : Bmid ⊆ B₁ := by
        intro x hx
        exact Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans (by norm_num))
      have hu' : ContDiffOn ℝ (0 + 1) u B₁ := hu
      have hdu : ContinuousOn (fderiv ℝ u) B₁ :=
        contDiffOn_zero.mp ((contDiffOn_succ_iff_fderiv_of_isOpen hopen₁).1 hu').2.2
      have hw : ContinuousOn w B₁ :=
        (ContinuousLinearMap.apply ℝ (Vec m) (b i)).continuous.comp_continuousOn hdu
      have hwbound (x : Vec (d + 1)) (hx : x ∈ B₁) : ‖w x‖ ≤ (M : ℝ) := by
        calc
          ‖w x‖ ≤ ‖fderiv ℝ u x‖ * ‖b i‖ := (fderiv ℝ u x).le_opNorm (b i)
          _ = ‖fderiv ℝ u x‖ := by rw [b.orthonormal.norm_eq_one i, mul_one]
          _ ≤ (M : ℝ) := hM x hx
      have hwmeas : AEStronglyMeasurable w (volume.restrict B₁) :=
        hw.aestronglyMeasurable hopen₁.measurableSet
      have hwAE : ∀ᵐ x ∂volume.restrict B₁, ‖w x‖ ≤ (M : ℝ) := by
        filter_upwards [ae_restrict_mem hopen₁.measurableSet] with x hx using hwbound x hx
      have hFc : ContinuousOn F B₁ := by
        first
        | exact hH.continuousOn (ne_of_gt hα)
        | exact hH.continuousOn hα
      have hFm : AEStronglyMeasurable F (volume.restrict B₁) :=
        hFc.aestronglyMeasurable hopen₁.measurableSet
      let A (j : Fin (d + 1)) (x : Vec (d + 1)) : Vec m := b.repr (b i) j • F x
      have hcoord (j : Fin (d + 1)) : b.repr (b i) j = if j = i then 1 else 0 := by
        first
        | rw [b.repr_apply_apply]
          exact (orthonormal_iff_ite.mp b.orthonormal) j i
        | rw [b.repr_self]
          simp [EuclideanSpace.single, Pi.single_apply, eq_comm]
      have hAi : A i = F := by
        funext x
        change b.repr (b i) i • F x = F x
        rw [hcoord i, if_pos rfl, one_smul]
      have hAj (j : Fin (d + 1)) (hj : j ≠ i) : A j = fun _ => 0 := by
        funext x
        simp only [A, hcoord, if_neg hj, zero_smul]
      have hA : ∀ j, HolderOnWith H α (A j) B₁ := by
        intro j
        by_cases hj : j = i
        · subst j
          rw [hAi]
          exact hH
        · rw [hAj j hj]
          intro x _ y _
          rw [edist_self]
          exact zero_le
      have hAb : ∀ j x, x ∈ B₁ → ‖A j x‖ ≤ (N : ℝ) := by
        intro j x hx
        by_cases hj : j = i
        · subst j
          rw [hAi]
          exact hN x hx
        · rw [hAj j hj, norm_zero]
          exact N.coe_nonneg
      have hweak : UnitBallWeakDivergence w A :=
        weakDivergence_directionalDerivative_of_weakPoisson u F (b i) N
          hu hFm hN hPoisson
      unfold UnitBallWeakDivergence at hweak
      obtain ⟨v, hvae, hv, hvbound, hvhold⟩ :=
        hdiv m w A M N H hwmeas hwAE hA hAb hweak
      change v =ᵐ[volume.restrict Bmid] w at hvae
      have heq : EqOn v w Bmid :=
        eqOn_of_ae_eq hvae hv.continuousOn (hw.mono hmid₁) (by
          rw [hopenmid.interior_eq]
          exact subset_closure)
      have hder (x : Vec (d + 1)) (hx : x ∈ Bhalf) :
          fderiv ℝ w x = fderiv ℝ v x := by
        have hlocal : w =ᶠ[𝓝 x] v := by
          filter_upwards [hopenmid.mem_nhds (hhalfmid hx)] with y hy using (heq hy).symm
        exact hlocal.fderiv_eq (𝕜 := ℝ)
      refine ⟨(hv.mono hhalfmid).congr (fun x hx => (heq (hhalfmid hx)).symm), ?_, ?_⟩
      · intro x hx
        rw [hder x hx]
        exact hvbound x (hhalfmid hx)
      · intro x hx y hy
        rw [hder x hx, hder y hy]
        exact hvhold x (hhalfmid hx) y (hhalfmid hy)

end Schauder
