import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphUniformRegularity

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Compact subcharts eventually have injective graph differentials when the
normal heights and their first derivatives converge locally uniformly to zero. -/
theorem eventually_contDiffAt_injective_fderiv_linkNormalGraphChart_of_uniform_c1_convergence
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {ι : Type*} {p : Filter ι} {v : ι → NormalSection Γ} {K : Set (Vec l)}
    (hK : IsCompact K) (hKSource : K ⊆ (A.param i).source)
    (hC1 : ∀ᶠ t in p, ContDiffOn ℝ 1 (fun q => (v t (A.param i q)).val) (A.param i).source)
    (hSmall : ∀ {S : Set (Vec l)}, IsCompact S → S ⊆ (A.param i).source →
      ∀ ε > (0 : ℝ), ∀ᶠ t in p, ∀ q ∈ S,
        ‖(v t (A.param i q)).val‖ < ε ∧ ‖fderiv ℝ (fun y => (v t (A.param i y)).val) q‖ < ε) :
    ∀ᶠ t in p, ∀ q ∈ K,
      let f := fun y => (linkNormalGraphChart A (v t) i y).val
      ContDiffAt ℝ 1 f q ∧ Function.Injective (fderiv ℝ f q) := by
  let good (t : ι) (q : Vec l) : Prop :=
    let f := fun y => (linkNormalGraphChart A (v t) i y).val
    ContDiffAt ℝ 1 f q ∧ Function.Injective (fderiv ℝ f q)
  have hlocal (q : Vec l) (hq : q ∈ K) : ∀ᶠ z : ι × Vec l in p ×ˢ 𝓝 q, good z.1 z.2 := by
    obtain ⟨r, ε, hr, hε, hSource, hCompact, hRegular⟩ :=
      exists_normalGraphChart_regular_ball A hsphere i (hKSource hq)
    have hball : ∀ᶠ s in 𝓝 q, s ∈ Metric.ball q r := Metric.ball_mem_nhds q hr
    have ht : ∀ᶠ t in p, ∀ s ∈ Metric.ball q r, good t s := by
      filter_upwards [hC1, hSmall hCompact hSource ε hε] with t ht htSmall
      have hballSource := Metric.ball_subset_closedBall.trans hSource
      exact (hRegular (v t) (ht.mono hballSource)
        (fun s hs => htSmall s (Metric.ball_subset_closedBall hs))).2
    exact (ht.prod_mk hball).mono fun z hz => hz.1 z.2 hz.2
  have hprod : ∀ᶠ z : ι × Vec l in p ×ˢ 𝓝ˢ K, good z.1 z.2 :=
    hK.mem_prod_nhdsSet_of_forall (s := {z : ι × Vec l | good z.1 z.2}) hlocal
  exact hprod.curry.mono fun _ ht => ht.self_of_nhdsSet

end Schauder.Analyticity
