import Schauder.Estimates.Translation.Trace.TranslationTrace

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

open Filter
open scoped ENNReal NNReal Topology

private theorem jointDist_le_two_mul_dist {n : ℕ} (p q : Point n) :
    jointDist p q ≤ 2 * dist p q := by
  have hrad : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have htan : ‖p.2 - q.2‖ ≤ dist p q := by
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_right _ _
  calc
    jointDist p q ≤ dist p q + dist p q := add_le_add hrad htan
    _ = 2 * dist p q := (two_mul _).symm

/-- Finite cylinder Hölder norm gives a joint interior forcing limit at every
spine point over the open unit ball. -/
theorem exists_forcing_spine_value {n : ℕ} {α : ℝ≥0} {f : Point n → E}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hf : cylHolder α 1 f < ⊤)
    {y : Vec n} (hy : y ∈ Metric.ball (0 : Vec n) 1) :
    ∃ b : E, has_spine_value 1 f y b := by
  have hα : 0 < (α : ℝ) := hα₀
  let ω : ℝ → ℝ := fun t => (cylHolder α 1 f).toReal * (2 * t) ^ (α : ℝ)
  have hω₀ : ω 0 = 0 := by
    simp only [ω, mul_zero, Real.zero_rpow hα.ne']
  have hω : ContinuousAt ω 0 := by
    have hbase : ContinuousAt (fun t : ℝ => 2 * t) 0 :=
      continuous_const.continuousAt.mul continuous_id.continuousAt
    exact continuous_const.continuousAt.mul (hbase.rpow_const (Or.inr hα.le))
  have hu : UniformContinuousOn f (cylinder n 1) := by
    refine Metric.uniformContinuousOn_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hω ε hε
    refine ⟨δ, hδ, ?_⟩
    intro p hp q hq hpq
    have hd : dist (dist p q) 0 < δ := by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    have hωpq : dist (ω (dist p q)) (ω 0) < ε := @hsmall (dist p q) hd
    rw [hω₀, Real.dist_eq, sub_zero] at hωpq
    calc
      dist (f p) (f q) = ‖f p - f q‖ := dist_eq_norm _ _
      _ ≤ (cylHolder α 1 f).toReal * (jointDist p q) ^ (α : ℝ) :=
        norm_sub_le_cylHolder_mul hα₀ hα₁ hf hp hq
      _ ≤ ω (dist p q) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (add_nonneg (abs_nonneg _) (norm_nonneg _))
            (jointDist_le_two_mul_dist p q) hα.le)
          ENNReal.toReal_nonneg
      _ ≤ |ω (dist p q)| := le_abs_self _
      _ < ε := hωpq
  have hclosure : (0, y) ∈ closure (cylinder n 1) := by
    rw [cylinder, closure_prod_eq, closure_Ioo (ne_of_lt (zero_lt_one : (0 : ℝ) < 1))]
    exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure hy⟩
  have hne : NeBot (𝓝[(cylinder n 1)] (0, y)) :=
    mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hcAmbient : Cauchy (𝓝 ((0, y) : Point n)) := cauchy_nhds
  have hc : Cauchy (𝓝[(cylinder n 1)] (0, y)) := by
    apply hcAmbient.mono <;>
      first | exact nhdsWithin_le_nhds | exact hne
  have hle : 𝓝[(cylinder n 1)] (0, y) ≤ 𝓟 (cylinder n 1) := by
    unfold nhdsWithin
    exact inf_le_right
  have hmap : Cauchy (map f (𝓝[(cylinder n 1)] (0, y))) := by
    apply Cauchy.map_of_le <;> assumption
  rw [cauchy_map_iff_exists_tendsto] at hmap
  exact hmap

end Schauder
