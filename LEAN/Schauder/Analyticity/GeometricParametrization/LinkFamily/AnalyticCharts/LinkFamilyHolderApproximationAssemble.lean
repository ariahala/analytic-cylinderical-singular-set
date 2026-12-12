import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Gluing chartwise uniform approximations by a smooth partition of unity -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped BigOperators ContDiff Manifold

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Smooth normal sections that approximate a common normal field uniformly on
individual closed chart cores assemble, using a fixed subordinate partition
of unity, into smooth normal sections converging uniformly on the link. -/
theorem AnnularChartCover.exists_smoothNormalApproximation_of_partition
    (C : AnnularChartCover A) (u : NormalSection Γ) (W : Fin C.count → ℕ → SmoothNormalSection A) :
    letI := A.chartedSpace
    ∀ ρ : SmoothPartitionOfUnity (Fin C.count) (𝓘(ℝ, Vec l)) Γ (univ : Set Γ),
      ρ.IsSubordinate (fun j => A.param (C.index j) '' ball (C.center j) (C.radius j)) →
      (∀ j, TendstoUniformlyOn
        (fun n (x : Vec l) => ((W j n).val (A.param (C.index j) x)).val)
        (fun x => (u (A.param (C.index j) x)).val) atTop (closedBall (C.center j) (C.radius j))) →
      ∃ V : ℕ → SmoothNormalSection A,
        (∀ n θ, ((V n).val θ).val = ∑ j, ρ j θ • ((W j n).val θ).val) ∧
        TendstoUniformly (fun n θ => ((V n).val θ).val) (fun θ => (u θ).val) atTop := by
  letI := A.chartedSpace
  letI := A.isManifold
  intro ρ hρ hW
  let S (n : ℕ) : NormalSection Γ := fun θ => ∑ j, ρ j θ • (W j n).val θ
  have hValues (n : ℕ) (θ : Γ) : (S n θ).val = ∑ j, ρ j θ • ((W j n).val θ).val := by
    simp only [S, Submodule.coe_sum, Submodule.coe_smul]
  have hSmooth (n : ℕ) (i : Fin A.count) (m : ℕ) :
      ContDiffOn ℝ m (fun x => (S n (A.param i x)).val) (A.param i).source := by
    simp_rw [hValues]
    apply ContDiffOn.sum
    intro j _
    have hWeight : ContDiffOn ℝ m (fun x => ρ j (A.param i x)) (A.param i).source := by
      intro x hx
      have h := (ρ j).contMDiff.contMDiffAt.comp x (A.contMDiffAt_param hx)
      have hc : ContDiffAt ℝ ∞ (fun x => ρ j (A.param i x)) x := h.contDiffAt
      exact ((contDiffAt_infty.mp hc) m).contDiffWithinAt
    exact hWeight.smul ((W j n).property i m)
  let V (n : ℕ) : SmoothNormalSection A := ⟨S n, hSmooth n⟩
  refine ⟨V, hValues, ?_⟩
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hAll : ∀ᶠ n in (atTop : Filter ℕ), ∀ j (x : Vec l),
      x ∈ closedBall (C.center j) (C.radius j) →
      dist (u (A.param (C.index j) x)).val ((W j n).val (A.param (C.index j) x)).val < ε / 2 :=
    Filter.eventually_all.mpr fun j => Metric.tendstoUniformlyOn_iff.mp (hW j) (ε / 2) (half_pos hε)
  filter_upwards [hAll] with n hn θ
  change dist (u θ).val (S n θ).val < ε
  have hOne : ∑ j, ρ j θ = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one (mem_univ θ)
  have hsum : (u θ).val - (S n θ).val =
      ∑ j, ρ j θ • ((u θ).val - ((W j n).val θ).val) := by
    rw [hValues]
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hOne, one_smul]
  have hterm (j : Fin C.count) :
      ‖ρ j θ • ((u θ).val - ((W j n).val θ).val)‖ ≤ ρ j θ * (ε / 2) := by
    rw [norm_smul, Real.norm_of_nonneg (ρ.nonneg j θ)]
    by_cases hzero : ρ j θ = 0
    · simp [hzero]
    · apply mul_le_mul_of_nonneg_left _ (ρ.nonneg j θ)
      obtain ⟨x, hx, hθ⟩ := hρ j (subset_tsupport _ hzero)
      rw [← hθ, ← dist_eq_norm]
      exact (hn j x (ball_subset_closedBall hx)).le
  calc
    dist (u θ).val (S n θ).val = ‖(u θ).val - (S n θ).val‖ := dist_eq_norm _ _
    _ = ‖∑ j, ρ j θ • ((u θ).val - ((W j n).val θ).val)‖ := congrArg norm hsum
    _ ≤ ∑ j, ‖ρ j θ • ((u θ).val - ((W j n).val θ).val)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ρ j θ * (ε / 2) := Finset.sum_le_sum fun j _ => hterm j
    _ = ε / 2 := by rw [← Finset.sum_mul, hOne, one_mul]
    _ < ε := half_lt_self hε

end

end Schauder.Analyticity
