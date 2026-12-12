import TauCeti.Analysis.Distribution.WaveFrontSet.Sobolev.Tempered
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Calculus.CoordinateDeriv

/-! Smooth local representatives of locally Sobolev functions of all orders. -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions SchwartzMap Topology
open Metric

namespace TauCeti

/-- An `L²` function whose distribution belongs to every local Sobolev
space in an open set agrees locally almost everywhere with a smooth function. -/
theorem exists_smooth_ae_eq_ball_of_forall_isLocallySobolevAt
    {n : ℕ} (Ω : Opens (CoordinateSpace n))
    (u : Lp ℂ 2 (volume : Measure (CoordinateSpace n)))
    (h : ∀ x ∈ Ω, ∀ s : ℝ,
      (TemperedDistribution.toDistribution Ω (u : 𝓢'(CoordinateSpace n, ℂ))).IsLocallySobolevAt s x)
    {x : CoordinateSpace n} {r : ℝ} (hr : closedBall x r ⊆ Ω) :
    ∃ g : CoordinateSpace n → ℂ, ContDiff ℝ ∞ g ∧ u =ᵐ[volume.restrict (ball x r)] g := by
  obtain ⟨χ, hχ, _⟩ := TestFunction.exists_complex_cutoff_tsupport_subset (n := ⊤)
    (isCompact_closedBall x r) Ω.isOpen hr subset_rfl
  let T := TemperedDistribution.toDistribution Ω (u : 𝓢'(CoordinateSpace n, ℂ))
  have hreg (s : ℝ) : TemperedDistribution.MemSobolev s 2 (T.cutoffTempered χ) :=
    Distribution.memSobolev_cutoffTempered_of_forall_isLocallySobolevAt fun y hy ↦
      h y (χ.tsupport_subset hy) s
  obtain ⟨g, hg, hpair⟩ :=
    TemperedDistribution.exists_contDiff_eq_integral_of_forall_memSobolev hreg
  obtain ⟨v, hv⟩ := TemperedDistribution.memSobolev_zero_iff.1 (hreg 0)
  have hvg : v =ᵐ[volume] g :=
    Lp.ae_eq_of_toTemperedDistribution_apply_eq v hg.continuous.locallyIntegrable
      (fun φ ↦ by rw [← hv, hpair])
  have hχu : LocallyIntegrable (fun y ↦ χ y • u y) volume := by
    have hm : MemLp ((χ : CoordinateSpace n → ℂ) • (u : CoordinateSpace n → ℂ)) 2
        (volume : Measure (CoordinateSpace n)) :=
      χ.memLp_top.smul (Lp.memLp u)
    exact hm.locallyIntegrable (by norm_num)
  have hvu : v =ᵐ[volume] fun y ↦ χ y • u y := by
    apply Lp.ae_eq_of_toTemperedDistribution_apply_eq v hχu
    intro φ
    rw [← hv, show T.cutoffTempered χ =
      TemperedDistribution.smulLeftCLM ℂ (χ : CoordinateSpace n → ℂ) u from
        Distribution.cutoffTempered_toDistribution _ _, TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply]
    simp_rw [SchwartzMap.smulLeftCLM_apply_apply
      (χ.hasCompactSupport.hasTemperateGrowth χ.contDiff), smul_eq_mul, mul_assoc, mul_left_comm]
  refine ⟨g, hg, ?_⟩
  filter_upwards [ae_restrict_of_ae (hvu.symm.trans hvg),
    ae_restrict_mem (μ := volume) (s := ball x r) isOpen_ball.measurableSet] with y hy hb
  simpa only [hχ.self_of_nhdsSet y (ball_subset_closedBall hb), one_smul] using hy

end TauCeti
