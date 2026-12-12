import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphUniformRegularity
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyUniformEmbedding

namespace Schauder.Analyticity

open Filter Set
open scoped Topology

variable {d l : ℕ} {Γ : Set (Vec d)}

private theorem continuous_linkDirection_of_contDiffOn_height (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : NormalSection Γ)
    (hv : ∀ i, ContDiffOn ℝ 1 (fun q => (v (A.param i q)).val) (A.param i).source) :
    Continuous (linkDirection v) := by
  have hHeight : Continuous (fun θ : Γ => (v θ).val) := by
    rw [continuous_iff_continuousAt]
    intro θ
    obtain ⟨i, hi⟩ := A.covers θ
    let x := A.param i
    have hChart : ContinuousAt (fun q => (v (x q)).val) (x.symm θ) :=
      (hv i).continuousOn.continuousAt (x.open_source.mem_nhds (x.map_target hi))
    have hInverse : ContinuousAt x.symm θ := x.continuousAt_symm hi
    have hLocal : ContinuousAt (fun η => (v (x (x.symm η))).val) θ := hChart.comp hInverse
    apply hLocal.congr
    filter_upwards [x.open_target.mem_nhds hi] with η hη
    rw [x.right_inv hη]
  let w (θ : Γ) := θ.val + (v θ).val
  have hw : Continuous w := continuous_subtype_val.add hHeight
  have hn (θ : Γ) : ‖w θ‖ ≠ 0 := by
    intro h
    have ht := linkDirection_mem_sphere v θ (hsphere θ)
    rw [Metric.mem_sphere, dist_zero_right] at ht
    change ‖(‖w θ‖⁻¹ : ℝ) • w θ‖ = 1 at ht
    simp [h] at ht
  exact (hw.norm.inv₀ hn).smul hw

/-- Normal graphs are eventually embeddings if their heights converge to zero
uniformly on the compact link and their chart differentials converge to zero
uniformly on compact subcharts. The parameter filter can vary the height in
all normal directions. -/
theorem eventually_isEmbedding_linkDirection_of_uniform_c1_convergence (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {ι : Type*} {p : Filter ι} {v : ι → NormalSection Γ}
    (hC1 : ∀ᶠ t in p, ∀ i, ContDiffOn ℝ 1 (fun q => (v t (A.param i q)).val) (A.param i).source)
    (hHeight : ∀ ε > (0 : ℝ), ∀ᶠ t in p, ∀ θ : Γ, ‖(v t θ).val‖ < ε)
    (hDerivative : ∀ (i : Fin A.count) {K : Set (Vec l)}, IsCompact K → K ⊆ (A.param i).source →
      ∀ ε > (0 : ℝ), ∀ᶠ t in p, ∀ q ∈ K,
        ‖fderiv ℝ (fun y => (v t (A.param i y)).val) q‖ < ε) :
    ∀ᶠ t in p, Topology.IsEmbedding (linkDirection (v t)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  apply eventually_isEmbedding_of_tendstoUniformly_of_locally_injOn
    continuous_subtype_val Subtype.val_injective (tendstoUniformly_linkDirection_of_height hsphere hHeight)
  · intro θ
    obtain ⟨i, hi⟩ := A.covers θ
    let x := A.param i
    let q₀ := x.symm θ
    obtain ⟨r, ε, hr, hε, hSource, hCompact, hLocal⟩ :=
      exists_normalGraphChart_regular_ball A hsphere i (x.map_target hi)
    let U : Set Γ := x.target ∩ x.symm ⁻¹' Metric.ball q₀ r
    have hU : U ∈ 𝓝 θ :=
      inter_mem (x.open_target.mem_nhds hi) ((x.continuousAt_symm hi) (Metric.ball_mem_nhds q₀ hr))
    refine ⟨U, hU, ?_⟩
    filter_upwards [hC1, hHeight ε hε, hDerivative i hCompact hSource ε hε] with t ht htHeight htDeriv
    have hBallSource := Metric.ball_subset_closedBall.trans hSource
    have hSmall (q : Vec l) (hq : q ∈ Metric.ball q₀ r) :
        ‖(v t (x q)).val‖ < ε ∧ ‖fderiv ℝ (fun y => (v t (x y)).val) q‖ < ε :=
      ⟨htHeight (x q), htDeriv q (Metric.ball_subset_closedBall hq)⟩
    have hInj := (hLocal (v t) ((ht i).mono hBallSource) hSmall).1
    intro η hη ζ hζ hEq
    have hη' : η ∈ x.target ∧ x.symm η ∈ Metric.ball q₀ r := hη
    have hζ' : ζ ∈ x.target ∧ x.symm ζ ∈ Metric.ball q₀ r := hζ
    have hEq' : linkDirection (v t) (x (x.symm η)) = linkDirection (v t) (x (x.symm ζ)) := by
      rwa [x.right_inv hη'.1, x.right_inv hζ'.1]
    have hCoordinates := hInj hη'.2 hζ'.2 hEq'
    simpa only [x.right_inv hη'.1, x.right_inv hζ'.1] using congrArg (fun q => x q) hCoordinates
  · exact hC1.mono fun t ht => continuous_linkDirection_of_contDiffOn_height A hsphere (v t) ht

end Schauder.Analyticity
