import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceChain
import TauCeti.Analysis.Holder.Normed

/-! # Evaluation of differentiated Hölder substitutions at both translated endpoints -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped ContDiff Topology NNReal

variable {E F G X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MetricSpace X] {α : ℝ≥0} {r : ℝ} {f : E → F}
  {Q : HolderSpace α X E → HolderSpace α X F}

omit [CompleteSpace F] in
/-- Constant perturbations of the field give a local section of evaluation. Hence
the pointwise source is analytic at every value of a field in the substitution ball. -/
theorem analyticAt_value_of_holderSubstitution (ha : AnalyticOnNhd ℝ Q (ball 0 r))
    (he : ∀ w ∈ ball 0 r, ∀ p, Q w p = f (w p))
    {w : HolderSpace α X E} (hw : w ∈ ball 0 r) (p : X) : AnalyticAt ℝ f (w p) := by
  let c : E →L[ℝ] HolderSpace α X E := HolderSpace.constL
  let g (y : E) := w + c (y - w p)
  have hg : AnalyticAt ℝ g (w p) :=
    analyticAt_const.add ((c.analyticAt _).comp (analyticAt_id.sub analyticAt_const))
  have hg0 : g (w p) = w := by simp [g]
  have hgb : g (w p) ∈ ball 0 r := by rwa [hg0]
  have hb : ∀ᶠ y in 𝓝 (w p), g y ∈ ball 0 r :=
    hg.continuousAt (isOpen_ball.mem_nhds hgb)
  have hq : AnalyticAt ℝ Q (g (w p)) := ha _ hgb
  have hev := ((HolderSpace.evalCLM (α := α) (Y := F) p).analyticAt _).comp (hq.comp hg)
  apply hev.congr
  filter_upwards [hb] with y hy
  change Q (g y) p = f y
  rw [he (g y) hy p]
  simp [g,c]

/-- The lifted derivative evaluated at a cylinder point equals the derivative of
the common jet function on the values of its input fields. -/
theorem iteratedFDeriv_apply_of_holderSubstitution_eqOn (ha : AnalyticOnNhd ℝ Q (ball 0 r))
    (he : ∀ w ∈ ball 0 r, ∀ p, Q w p = f (w p))
    {w : HolderSpace α X E} (hw : w ∈ ball 0 r) (p : X) (j : ℕ)
    (z : Fin j → HolderSpace α X E) :
    iteratedFDeriv ℝ j Q w z p = iteratedFDeriv ℝ j f (w p) (fun i => z i p) := by
  let e : HolderSpace α X E →L[ℝ] E := HolderSpace.evalCLM p
  let l : HolderSpace α X F →L[ℝ] F := HolderSpace.evalCLM p
  have heq : l ∘ Q =ᶠ[𝓝 w] f ∘ e := by
    filter_upwards [isOpen_ball.mem_nhds hw] with w' hw'
    exact he w' hw' p
  have h := (heq.iteratedFDeriv ℝ j).eq_of_nhds
  have hf := analyticAt_value_of_holderSubstitution ha he hw p
  let s := {a : E | AnalyticAt ℝ f a}
  have hs : IsOpen s := isOpen_iff_mem_nhds.mpr fun x hx => (show AnalyticAt ℝ f x from hx).eventually_analyticAt
  have hfs : ContDiffOn ℝ (j : ℕ) f s := fun x hx =>
    (show AnalyticAt ℝ f x from hx).contDiffAt.contDiffWithinAt
  have hp : e w ∈ s := hf
  have hr := e.iteratedFDerivWithin_comp_right hfs hs.uniqueDiffOn
    (hs.preimage e.continuous).uniqueDiffOn hp le_rfl
  rw [iteratedFDerivWithin_of_isOpen j (hs.preimage e.continuous) hp,
    iteratedFDerivWithin_of_isOpen j hs hp] at hr
  rw [l.iteratedFDeriv_comp_left ((ha _ hw).contDiffAt (n := (j : ℕ))) le_rfl,
    hr] at h
  exact congrArg (fun M => M z) h

/-- A finite collection of Hölder fields representing the spatial jets gives the
actual spatial derivative of the full source under evaluation. No Hölder-space
derivative of the translation action occurs. -/
theorem stationarySourceChainJet_apply_eq_iteratedFDeriv (ha : AnalyticOnNhd ℝ Q (ball 0 r))
    (he : ∀ w ∈ ball 0 r, ∀ p, Q w p = f (w p))
    {w : HolderSpace α X E} (hw : w ∈ ball 0 r) {m : ℕ} (hm : 0 < m)
    (top : HolderSpace α X E) (z : (c : OrderedFinpartition m) → Fin c.length → HolderSpace α X E)
    (p : X) {g : G → E} {x : G} (hg : ContDiffAt ℝ m g x) (v : Fin m → G)
    (hwg : w p = g x) (ht : top p = iteratedFDeriv ℝ m g x v)
    (hz : ∀ c : OrderedFinpartition m, 2 ≤ c.length → ∀ i, z c i p =
      iteratedFDeriv ℝ (c.partSize i) g x (v ∘ c.emb i)) :
    stationarySourceChainJet Q w top z p = iteratedFDeriv ℝ m (f ∘ g) x v := by
  have hfd := iteratedFDeriv_apply_of_holderSubstitution_eqOn ha he hw p 1 (fun _ => top)
  simp only [iteratedFDeriv_one_apply] at hfd
  have hf := analyticAt_value_of_holderSubstitution ha he hw p
  rw [hwg] at hf
  rw [← stationarySourceChainJet_eq_iteratedFDeriv hm hf.contDiffAt hg v]
  unfold stationarySourceChainJet
  rw [HolderSpace.add_apply, HolderSpace.sum_apply, hfd, hwg, ht]
  congr 1
  apply Finset.sum_congr rfl
  intro c hc
  rw [iteratedFDeriv_apply_of_holderSubstitution_eqOn ha he hw p, hwg]
  exact congrArg _ (funext (hz c (Finset.mem_filter.mp hc).2))

end Schauder.Analyticity
