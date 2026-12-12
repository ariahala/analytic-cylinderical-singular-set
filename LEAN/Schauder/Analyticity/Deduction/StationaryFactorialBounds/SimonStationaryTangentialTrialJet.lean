import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrialDerivative
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrialSlope

/-! # Strong axial differentiation of the full physical mixed jet -/

namespace Schauder.Analyticity.SimonWeakTranslationTrial

open Filter Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1800
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R S : ℝ}

private theorem mixedSeminorm_le_eight_mul_of_limit (Q : ℕ → SimonWeakTranslationTrial A k n s R)
    (D : SimonWeakTranslationTrial A k n s R) (α B : ℝ≥0)
    (hX : ∀ i, (Q i).mixedSeminorm α ≤ (B : ℝ≥0∞))
    (hD : ∀ p ∈ cylinder n R, Tendsto (fun i => (Q i).mixedArguments p) atTop (𝓝 (D.mixedArguments p))) :
    D.mixedSeminorm α ≤ 8 * (B : ℝ≥0∞) := by
  have component {E : Type} [NormedAddCommGroup E] (P : SimonMixedArguments A k n s → E) (hP : Continuous P)
      (h : ∀ i, cylHolder α R (P ∘ (Q i).mixedArguments) ≤ (B : ℝ≥0∞)) :
      cylHolder α R (P ∘ D.mixedArguments) ≤ (B : ℝ≥0∞) :=
    cylHolder_le_of_eventually_le_of_pointwise_tendsto atTop α R
      (fun p hp => hP.continuousAt.tendsto.comp (hD p hp)) (Eventually.of_forall h)
  have hTerms (i : ℕ) := cylMinimalXOn_summands_le (n := n) (s := s) A k α R (hX i)
  simp only [mixedSeminorm, cylMinimalXOn, cylScaledHolderOn_one_cylinder]
  refine (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (component (fun x => x.1.1.1) (by fun_prop) (fun i => (hTerms i).1))
    (component (fun x => x.1.1.2) (by fun_prop) (fun i => (hTerms i).2.1)))
    (component (fun x => x.1.2.1) (by fun_prop) (fun i => (hTerms i).2.2.1)))
    (component (fun x => x.1.2.2) (by fun_prop) (fun i => (hTerms i).2.2.2.1)))
    (component (fun x => x.2.1.1) (by fun_prop) (fun i => (hTerms i).2.2.2.2.1)))
    (component (fun x => x.2.1.2) (by fun_prop) (fun i => (hTerms i).2.2.2.2.2.1)))
    (component (fun x => x.2.2.1) (by fun_prop) (fun i => (hTerms i).2.2.2.2.2.2.1)))
    (component (fun x => x.2.2.2) (by fun_prop) (fun i => (hTerms i).2.2.2.2.2.2.2))).trans_eq (by ring)

/-- Simultaneous differentiation of all eight weighted physical fields, including the
Sobolev representatives of the angular components. Only a sequence of fixed-step
estimates and interior Hölder continuity are needed. -/
theorem exists_axialDerivativeTrial_mixedArguments (T : SimonWeakTranslationTrial A k n s S)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s) (v : Vec n) {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) (hfit : ∀ i, ‖t i • v‖ + R ≤ S)
    (α B : ℝ≥0) (hα : 0 < α) (hα₁ : α ≤ 1) (hT : T.mixedSeminorm α < ⊤)
    (hX : ∀ i, (T.diffQuotTrial hs (t i) v (hfit i)).mixedSeminorm α ≤ (B : ℝ≥0∞)) :
    ∃ D : SimonWeakTranslationTrial A k n s R,
      D.height = dirDeriv (0,v) T.height ∧ D.center = dirDeriv (0,v) T.center ∧
      D.label = dirDeriv (0,v) T.label ∧ D.mixedSeminorm α ≤ 8 * (B : ℝ≥0∞) ∧
      HasAxialDerivativeOn v R T.mixedArguments D.mixedArguments := by
  let : CompleteSpace (LinkSobolev A s) := isClosed_closure.completeSpace_coe
  let : CompleteSpace (LinkTensorSobolev A 1 s) := isClosed_closure.completeSpace_coe
  let : CompleteSpace (LinkTensorSobolev A 2 s) := isClosed_closure.completeSpace_coe
  let : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  let : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.completeSpace ℝ _
  let Q (i : ℕ) := T.diffQuotTrial hs (t i) v (hfit i)
  let W (p : Point n) := deriv (fun b : ℝ => T.mixedArguments (spineRescale (b • v) 1 p)) 0
  have hRS := (le_add_of_nonneg_left (norm_nonneg _)).trans (hfit 0)
  have hsub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  have hc := (uniformContinuousOn_of_cylHolder hα ((T.cylHolder_mixedArguments_le α).trans_lt hT)).continuousOn
  have hDer : HasAxialDerivativeOn v R T.mixedArguments W := by
    intro p hp
    apply DifferentiableAt.hasDerivAt
    refine differentiableAt_axialSlice_of_quotient_holder v (hc.mono hsub) ht (B := B) hα ?_ hp
    intro i
    rw [cylHolder_congr α R (v := (Q i).mixedArguments)
      (fun x hx => (T.mixedArguments_diffQuotTrial hs (t i) v (hfit i) hx).symm)]
    exact ((Q i).cylHolder_mixedArguments_le α).trans (hX i)
  have hlim (p : Point n) (hp : p ∈ cylinder n R) :
      Tendsto (fun i => (Q i).mixedArguments p) atTop (𝓝 (W p)) := by
    have h := (hDer p hp).tendsto_slope_zero.comp ht
    have he : spineRescale ((0 : ℝ) • v) 1 p = p := by simp [spineRescale]
    have hq (i : ℕ) : (Q i).mixedArguments p = tangentialDiffQuot (t i) v T.mixedArguments p :=
      T.mixedArguments_diffQuotTrial hs (t i) v (hfit i) hp
    simpa only [hq, tangentialDiffQuot,
      Function.comp_def, zero_add, he] using h
  obtain ⟨⟨hH,hGh,hJh⟩,⟨hC,hG₀,hJ₀⟩,hL,hG₁,hJ₁⟩ :=
    T.axialDerivativeTrial_jet_limits hs v ht hfit α B hα hα₁ hX
  have hVal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : Point n → E}
      (hz : ContDiffOn ℝ 2 z (cylinder n S)) (p : Point n) (hp : p ∈ cylinder n R) :=
    tendsto_tangentialDiffQuot_sequence_at v ht
      ((hz.contDiffAt ((cylinderOpens n S).isOpen.mem_nhds (hsub hp))).differentiableAt (by decide))
  let X := SimonMixedArguments A k n s
  let U (w : X) := w.1.1.2.ofLp.2
  let M (w : X) := w.1.2.1.ofLp.2.ofLp.1
  let H (w : X) := w.1.2.1.ofLp.2.ofLp.2.ofLp.2
  have hU : Continuous U := by dsimp only [U]; fun_prop
  have hM : Continuous M := by dsimp only [M]; fun_prop
  have hA : Continuous H := by dsimp only [H]; fun_prop
  let D : SimonWeakTranslationTrial A k n s R := {
    height := dirDeriv (0,v) T.height
    center := dirDeriv (0,v) T.center
    label := dirDeriv (0,v) T.label
    angularGradient := U ∘ W
    mixedHessian := M ∘ W
    angularHessian := H ∘ W
    high := fun p hp => is_high_link_section_of_tendsto A k (hVal T.contDiffOn_height p hp)
      (Eventually.of_forall fun i => (Q i).high p hp)
    weakHeight := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr hH
    weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr hC
    weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr hL
    blocks := fun _ p hp => by
      have hd (j : Fin (n+1)) := (WeakJetTendsto.of_tendsto (hGh p hp)).clm
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n+1) => LinkSobolev A s) j)
      exact has_cone_angular_blocks_of_weakJetTendsto A hs hs₂ atTop p
        (Eventually.of_forall fun i => (Q i).blocks hs₂ p hp)
        (.of_tendsto ((hVal T.contDiffOn_height p hp).const_smul p.1⁻¹)) hd (hd 0)
        (.of_tendsto (hU.continuousAt.tendsto.comp (hlim p hp)))
        (.of_tendsto (hM.continuousAt.tendsto.comp (hlim p hp)))
        (.of_tendsto (hA.continuousAt.tendsto.comp (hlim p hp))) }
  have hD (p : Point n) (hp : p ∈ cylinder n R) :
      Tendsto (fun i => (Q i).mixedArguments p) atTop (𝓝 (D.mixedArguments p)) := by
    have pair {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
        {f : ℕ → E} {g : ℕ → F} {a b} (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
        Tendsto (fun i => WithLp.toLp 2 (f i,g i)) atTop (𝓝 (WithLp.toLp 2 (a,b))) :=
      (WithLp.prod_continuous_toLp 2 E F).continuousAt.tendsto.comp (hf.prodMk_nhds hg)
    have hu := hU.continuousAt.tendsto.comp (hlim p hp)
    have hm := hM.continuousAt.tendsto.comp (hlim p hp)
    have ha := hA.continuousAt.tendsto.comp (hlim p hp)
    exact ((((hVal T.contDiffOn_height p hp).const_smul p.1⁻¹).prodMk_nhds (pair (hGh p hp) hu)).prodMk_nhds
      ((pair (hJh p hp) (pair hm (pair hm ha))).prodMk_nhds (hG₀ p hp))).prodMk_nhds
      (((hJ₀ p hp).prodMk_nhds (hVal T.contDiffOn_label p hp)).prodMk_nhds
        (((hG₁ p hp).const_smul p.1).prodMk_nhds ((hJ₁ p hp).const_smul p.1)))
  refine ⟨D,rfl,rfl,rfl,mixedSeminorm_le_eight_mul_of_limit Q D α B hX hD,?_⟩
  intro p hp
  rw [← tendsto_nhds_unique (hlim p hp) (hD p hp)]
  exact hDer p hp

end
end Schauder.Analyticity.SimonWeakTranslationTrial
