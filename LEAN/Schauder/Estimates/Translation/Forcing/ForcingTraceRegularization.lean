import Schauder.Estimates.Translation.Forcing.ForcingTraceExtension
import Schauder.Estimates.Translation.Trace.TraceMollifier

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Filter
open scoped ENNReal NNReal Topology

/-- The fixed tangential bump for regularizing the forcing trace. -/
noncomputable def standardTraceBump (n : ℕ) : ContDiffBump (0 : Vec n) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem norm_sub_spine_le {n : ℕ} {α : ℝ≥0} {f : Point n → E}
    (h0 : 0 < α) (h1 : α < 1) (hf : cylHolder α 1 f < ⊤)
    {p : Point n} (hp : p ∈ cylinder n 1) {b : E}
    (hb : has_spine_value 1 f p.2 b) :
    ‖f p - b‖ ≤ (cylHolder α 1 f).toReal * p.1 ^ (α : ℝ) := by
  let M := (cylHolder α 1 f).toReal
  let l := 𝓝[cylinder n 1] (0, p.2)
  have hp0 : 0 < p.1 := hp.1.1
  have hclosure : (0, p.2) ∈ closure (cylinder n 1) := by
    rw [cylinder, closure_prod_eq, closure_Ioo (ne_of_lt (zero_lt_one : (0 : ℝ) < 1))]
    exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure hp.2⟩
  let : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have htrace : Tendsto f l (𝓝 b) := hb
  have hleft : Tendsto (fun q => ‖f p - f q‖) l (𝓝 ‖f p - b‖) :=
    (tendsto_const_nhds.sub htrace).norm
  have hcont : Continuous (jointDist p) := by
    unfold jointDist
    fun_prop
  have hdist : jointDist p (0, p.2) = p.1 := by
    simp only [jointDist, sub_zero, sub_self, norm_zero, add_zero, abs_of_pos hp0]
  have hright :
      Tendsto (fun q => M * jointDist p q ^ (α : ℝ)) l
        (𝓝 (M * jointDist p (0, p.2) ^ (α : ℝ))) :=
    (continuous_const.continuousAt.mul
      (hcont.continuousAt.rpow_const (Or.inr α.coe_nonneg))).continuousWithinAt
  rw [hdist] at hright
  apply le_of_tendsto_of_tendsto hleft hright
  have hmem : ∀ᶠ q in l, q ∈ cylinder n 1 := self_mem_nhdsWithin
  filter_upwards [hmem] with q hq
  exact norm_sub_le_cylHolder_mul h0 h1 hf hp hq

/-- The global forcing trace and its mollification retain the quantitative
bounds needed for the first smoothing step. -/
theorem exists_regularized_forcing_trace {n : ℕ} {α : ℝ≥0} {f : Point n → E}
    (h0 : 0 < α) (h1 : α < 1) (hf : cylHolder α 1 f < ⊤) :
    let M := (cylHolder α 1 f).toReal
    ∃ G : Vec n → E,
      (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y (G y)) ∧
      (∀ y, ‖G y‖ ≤ M) ∧ HolderWith (cylHolder α 1 f).toNNReal α G ∧
      (∀ p q : Point n, ‖traceMollify (standardTraceBump n) G p -
        traceMollify (standardTraceBump n) G q‖ ≤ M * jointDist p q ^ (α : ℝ)) ∧
      (∀ (r : ℝ), 0 ≤ r → ∀ y : Vec n, ‖traceMollify (standardTraceBump n) G (r, y) -
        G y‖ ≤ M * r ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ‖f p - G p.2‖ ≤ M * p.1 ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ‖f p - traceMollify (standardTraceBump n) G p‖ ≤
        2 * M * p.1 ^ (α : ℝ)) := by
  let M := (cylHolder α 1 f).toReal
  obtain ⟨G, htrace, hnorm, hholder⟩ := exists_bounded_holderWith_forcing_extension h0 h1 hf
  have hradial (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖f p - G p.2‖ ≤ M * p.1 ^ (α : ℝ) :=
    norm_sub_spine_le h0 h1 hf hp (htrace p.2 hp.2)
  have hbump : (standardTraceBump n).rOut ≤ 1 := le_rfl
  have happrox (r : ℝ) (hr : 0 ≤ r) (y : Vec n) :
      ‖traceMollify (standardTraceBump n) G (r, y) - G y‖ ≤ M * r ^ (α : ℝ) := by
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using
      traceMollify_approx (standardTraceBump n) hbump
        (cylHolder α 1 f).toNNReal α h0 h1 hholder r hr y
  refine ⟨G, htrace, hnorm, hholder, ?_, happrox, hradial, ?_⟩
  · intro p q
    simpa only [ENNReal.coe_toNNReal_eq_toReal] using
      traceMollify_holder (standardTraceBump n) hbump
        (cylHolder α 1 f).toNNReal α h0 h1 hholder p q
  · intro p hp
    have hp0 : 0 < p.1 := hp.1.1
    let m := traceMollify (standardTraceBump n) G p
    change ‖f p - m‖ ≤ 2 * M * p.1 ^ (α : ℝ)
    have hm : ‖m - G p.2‖ ≤ M * p.1 ^ (α : ℝ) :=
      happrox p.1 hp0.le p.2
    calc
      ‖f p - m‖ ≤ ‖f p - G p.2‖ + ‖G p.2 - m‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖f p - G p.2‖ + ‖m - G p.2‖ := by rw [norm_sub_rev (G p.2) m]
      _ ≤ M * p.1 ^ (α : ℝ) + M * p.1 ^ (α : ℝ) := add_le_add (hradial p hp) hm
      _ = 2 * M * p.1 ^ (α : ℝ) := by rw [← add_mul, ← two_mul]

end Schauder
