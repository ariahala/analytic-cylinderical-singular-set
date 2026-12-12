import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Schauder.Analysis.Holder.CylinderHolderBound
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear

/-! Simultaneous weak limits of bounded cylinder jets and their chart identities. -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace NNReal Topology

open private AngularChartEquations angularChartEquations_iff
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear
open private tensorValueCLM scalarJetCLM cellRestrict axialMixedCoefficient
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionTensor

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Weak convergence tested against continuous real linear functionals. -/
def WeakJetTendsto (u : ι → E) (L : Filter ι) (x : E) : Prop :=
  ∀ g : E →L[ℝ] ℝ, Tendsto (fun i => g (u i)) L (𝓝 (g x))

theorem WeakJetTendsto.of_tendsto {u : ι → E} {L : Filter ι} {x : E} (h : Tendsto u L (𝓝 x)) :
    WeakJetTendsto u L x := fun g => g.continuous.continuousAt.tendsto.comp h

theorem WeakJetTendsto.clm {u : ι → E} {L : Filter ι} {x : E} (h : WeakJetTendsto u L x)
    (P : E →L[ℝ] F) : WeakJetTendsto (fun i => P (u i)) L (P x) := fun g => h (g.comp P)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem WeakJetTendsto.add {u w : ι → E} {L : Filter ι} {x y : E}
    (h : WeakJetTendsto u L x) (h' : WeakJetTendsto w L y) :
    WeakJetTendsto (fun i => u i + w i) L (x + y) := fun g => by
  simpa only [map_add] using (h g).add (h' g)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem WeakJetTendsto.sub {u w : ι → E} {L : Filter ι} {x y : E}
    (h : WeakJetTendsto u L x) (h' : WeakJetTendsto w L y) :
    WeakJetTendsto (fun i => u i - w i) L (x - y) := fun g => by
  simpa only [map_sub] using (h g).sub (h' g)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem WeakJetTendsto.smul {u : ι → E} {L : Filter ι} {x : E}
    (h : WeakJetTendsto u L x) (c : ℝ) :
    WeakJetTendsto (fun i => c • u i) L (c • x) := fun g => by
  simpa only [map_smul] using (h g).const_smul c

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem WeakJetTendsto.norm_le {u : ι → E} {L : Filter ι} [NeBot L] {x : E} {B : ℝ}
    (h : WeakJetTendsto u L x) (hB : ∀ᶠ i in L, ‖u i‖ ≤ B) : ‖x‖ ≤ B := by
  obtain ⟨g, hg, hx⟩ := exists_dual_vector'' ℝ x
  change g x = ‖x‖ at hx
  rw [← hx]
  apply le_of_tendsto (h g)
  filter_upwards [hB] with i hi
  calc
    g (u i) ≤ ‖g (u i)‖ := le_abs_self _
    _ ≤ 1 * ‖u i‖ := g.le_of_opNorm_le hg _
    _ ≤ B := by simpa only [one_mul] using hi

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem WeakJetTendsto.eq_of_eventuallyEq {u w : ι → E} {L : Filter ι} [NeBot L] {x y : E}
    (h : WeakJetTendsto u L x) (h' : WeakJetTendsto w L y) (he : u =ᶠ[L] w) : x = y := by
  have h0 : ∀ᶠ i in L, ‖u i - w i‖ ≤ 0 := by
    filter_upwards [he] with i hi
    rw [hi, sub_self, norm_zero]
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((h.sub h').norm_le h0) (norm_nonneg _)))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A common ultrafilter gives weak limits to all bounded Hilbert vectors. -/
theorem exists_weakJetTendsto_of_norm_le (L : Ultrafilter ι) {u : ι → H} {B : ℝ}
    (hB : ∀ i, ‖u i‖ ≤ B) : ∃ x : H, WeakJetTendsto u (L : Filter ι) x := by
  let J := InnerProductSpace.toDual ℝ H
  let W (i : ι) : WeakDual ℝ H := (J (u i)).toWeakDual
  let D : Set (WeakDual ℝ H) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ H) B
  have hD : D ∈ Ultrafilter.map W L := by
    rw [Ultrafilter.mem_map]
    apply Filter.Eventually.of_forall
    intro i
    change (J (u i)).toWeakDual.toStrongDual ∈ closedBall (0 : StrongDual ℝ H) B
    rw [StrongDual.toStrongDual_toWeakDual, Metric.mem_closedBall, dist_zero_right, J.norm_map]
    exact hB i
  obtain ⟨W₀, _, hWeak⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ H) B).ultrafilter_le_nhds'
    (Ultrafilter.map W L) hD
  have hW : Tendsto W (L : Filter ι) (𝓝 W₀) := by
    rw [Ultrafilter.coe_map] at hWeak
    exact hWeak
  let x := J.symm W₀.toStrongDual
  refine ⟨x, fun g => ?_⟩
  let v := J.symm g
  have heval (a : H) : J a v = g a := by
    change ⟪a, J.symm g⟫_ℝ = _
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hWi (i : ι) : W i v = g (u i) := heval (u i)
  have hWlim : W₀ v = g x := by
    change W₀.toStrongDual v = _
    rw [← show J x = W₀.toStrongDual from J.apply_symm_apply _]
    exact heval x
  have hEval : Tendsto (fun i => W i v) (L : Filter ι) (𝓝 (W₀ v)) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) v).continuousAt.tendsto.comp hW
  simpa only [hWi, hWlim] using hEval

/-- Pointwise weak limits taken along the same ultrafilter preserve each
uniform pointwise bound and each pairwise Hölder increment. -/
theorem exists_weakJetTendsto_cylHolder_le {n : ℕ} (L : Ultrafilter ι)
    (α : ℝ≥0) (R : ℝ) (u : ι → Point n → H) (B : ℝ≥0)
    (hB : ∀ i, cylHolder α R (u i) ≤ (B : ℝ≥0∞)) :
    ∃ x : Point n → H, (∀ p ∈ cylinder n R, WeakJetTendsto (fun i => u i p) (L : Filter ι) (x p)) ∧
      cylHolder α R x ≤ ((B + B : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hA (i : ι) (p : Point n) (hp : p ∈ cylinder n R) : ‖u i p‖ ≤ (B : ℝ) := by
    have hs : cylSup R (u i) ≤ (B : ℝ≥0∞) := le_self_add.trans (hB i)
    exact (norm_le_toReal_cylSup (hs.trans_lt ENNReal.coe_lt_top) hp).trans
      (by simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top hs)
  have hLim (p : Point n) (hp : p ∈ cylinder n R) :
      ∃ x : H, WeakJetTendsto (fun i => u i p) (L : Filter ι) x :=
    exists_weakJetTendsto_of_norm_le L (fun i => hA i p hp)
  choose x₀ hx₀ using hLim
  let x (p : Point n) := if hp : p ∈ cylinder n R then x₀ p hp else 0
  have hx (p : Point n) (hp : p ∈ cylinder n R) : WeakJetTendsto (fun i => u i p) (L : Filter ι) (x p) := by
    simpa only [x, dite_eq_left hp] using hx₀ p hp
  refine ⟨x, hx, cylHolder_le_of_pointwise α R x B B ?_ ?_⟩
  · intro p hp
    exact (hx p hp).norm_le (Eventually.of_forall fun i => hA i p hp)
  · intro p hp q hq
    apply ((hx p hp).sub (hx q hq)).norm_le
    exact Eventually.of_forall fun i =>
      (norm_sub_le_cylHolder_mul_on ((hB i).trans_lt ENNReal.coe_lt_top) hp hq).trans
        (mul_le_mul_of_nonneg_right
          (by simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono ENNReal.coe_ne_top (hB i))
          (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))

variable {l d n s : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 1000000 in
/-- The angular chart identities are closed under common weak limits of
their section values and first base derivatives. -/
theorem has_cone_angular_blocks_of_weakJetTendsto
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (L : Filter ι) [NeBot L] (p : Point n)
    {z q : ι → Point n → LinkSobolev A s} {z₀ q₀ : Point n → LinkSobolev A s}
    {U : ι → LinkTensorSobolev A 1 s} {U₀ : LinkTensorSobolev A 1 s}
    {M : ι → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {M₀ : PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {T : ι → LinkTensorSobolev A 2 s} {T₀ : LinkTensorSobolev A 2 s}
    (h : ∀ᶠ i in L, has_cone_angular_blocks A hs (z i) (q i) p (U i) (M i) (T i))
    (hq : WeakJetTendsto (fun i => q i p) L (q₀ p))
    (hd : ∀ j : Fin (n + 1), WeakJetTendsto (fun i => dirDeriv (coordDir n j) (z i) p)
      L (dirDeriv (coordDir n j) z₀ p))
    (hr : WeakJetTendsto (fun i => dirDeriv (radialDir n) (z i) p) L (dirDeriv (radialDir n) z₀ p))
    (hU : WeakJetTendsto U L U₀) (hM : WeakJetTendsto M L M₀) (hT : WeakJetTendsto T L T₀) :
    has_cone_angular_blocks A hs z₀ q₀ p U₀ M₀ T₀ := by
  apply (angularChartEquations_iff A hsphere hs z₀ q₀ p U₀ M₀ T₀).mp
  intro i
  let P := cellRestrict A i
  let T₁ := tensorValueCLM A 1 s i
  let T₂ := tensorValueCLM A 2 s i
  let J₁ := scalarJetCLM A (show 1 ≤ s by omega) i
  let J₂ := scalarJetCLM A hs i
  let Lg := metricLinkTensorCLM A hsphere s
  have hChart : ∀ᶠ j in L, AngularChartEquations A hsphere hs (q j p)
      (fun a => dirDeriv (coordDir n a) (z j) p) (dirDeriv (radialDir n) (z j) p) (U j) (M j) (T j) := by
    filter_upwards [h] with j hj
    exact (angularChartEquations_iff A hsphere hs (z j) (q j) p (U j) (M j) (T j)).mpr hj
  refine ⟨?_, ?_, ?_⟩
  · intro a
    exact (hU.clm (P.comp (T₁ a))).eq_of_eventuallyEq (hq.clm (P.comp (J₁ a)))
      (hChart.mono fun _ h' => (h' i).1 a)
  · intro j a
    let L₁ := (P.comp (T₁ a)).comp (PiLp.proj 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s) j)
    have he := (hM.clm L₁).eq_of_eventuallyEq
      (((hd j).clm (P.comp (J₁ a))).sub
        ((hq.clm (P.comp (J₁ a))).smul (axialMixedCoefficient j))) (by
          filter_upwards [hChart] with b hb
          have he := (hb i).2.1 j a
          change P (T₁ a (M b j)) = P (J₁ a (dirDeriv (coordDir n j) (z b) p) -
            axialMixedCoefficient j • J₁ a (q b p)) at he
          simpa only [L₁, ContinuousLinearMap.comp_apply, PiLp.proj_apply, map_sub, map_smul] using he)
    simpa only [L₁, ContinuousLinearMap.comp_apply, PiLp.proj_apply, map_sub, map_smul] using he
  · intro a
    have he := (hT.clm (P.comp (T₂ a))).eq_of_eventuallyEq
      ((hq.clm (P.comp (J₂ a))).add (hr.clm ((P.comp (T₂ a)).comp Lg))) (by
        filter_upwards [hChart] with j hj
        have he := (hj i).2.2 a
        change P (T₂ a (T j)) = P (J₂ a (q j p) + T₂ a (Lg (dirDeriv (radialDir n) (z j) p))) at he
        simpa only [ContinuousLinearMap.comp_apply, map_add] using he)
    simpa only [ContinuousLinearMap.comp_apply, map_add] using he

end Schauder.Analyticity
