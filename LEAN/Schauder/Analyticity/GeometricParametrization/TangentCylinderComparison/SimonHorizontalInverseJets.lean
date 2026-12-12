import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessAxialInverse
import Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds

/-! # Uniform higher derivative bounds for the axial inverse substitution -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped ContDiff Topology BigOperators

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bound through order `m` depending only on the forward higher derivative bounds and the
lower bound on the forward differential. Both functions need only be smooth at the relevant points. -/
theorem exists_inverseJetBound (m : ℕ) (M : ℕ → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F V : E → E) (p : E),
      ContDiffAt ℝ ∞ F (V p) → ContDiffAt ℝ ∞ V p → F ∘ V =ᶠ[𝓝 p] id →
      (∀ w, ‖w‖ ≤ 2 * ‖fderiv ℝ F (V p) w‖) →
      (∀ k, 2 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k F (V p)‖ ≤ M k) →
      ∀ k, 1 ≤ k → k ≤ m → ‖iteratedFDeriv ℝ k V p‖ ≤ B := by
  obtain ⟨B, hB, hLift⟩ := exists_linearLift_jetBound (E := E) (X := E) (Y := E)
    m M 2 (by norm_num)
  exact ⟨B, hB, fun F V p hF hV hFV hD hM =>
    hLift F V (ContinuousLinearMap.id ℝ E) p ContinuousLinearMap.norm_id_le hF hV hFV hD hM⟩

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Higher derivatives of the full axial inverse substitution are uniformly bounded whenever
the forward substitutions obey common bounds at the aligned preimages. -/
theorem exists_witnessAxialInverse_substitution_jetBound (m : ℕ) (M : ℕ → ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {C : AnnularChartCover A} {G : ℝ × Γ × Vec n → Vec n},
      WitnessAxialSmall C G → ∀ (i : Fin C.count) (p : ℝ × Vec l × Vec n),
      p.1 ∈ Ioo (1 / 3) 3 → p.2.1 ∈ closedBall (C.center i) (C.radius i) → ‖p.2.2‖ < 2 →
      let g := witnessAxialChart A (C.index i) G
      let Z := witnessAxialChart A (C.index i) (witnessAxialInverse G)
      let S := fun x : ℝ × Vec l × Vec n ↦ (x.1, x.2.1, Z x)
      let F := fun x : ℝ × Vec l × Vec n ↦ (x.1, x.2.1, x.2.2 + g x)
      (∀ j, 2 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j F (S p)‖ ≤ M j) →
      ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j S p‖ ≤ B := by
  let : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (ℝ × Vec l × Vec n) := Prod.continuousSMul
  obtain ⟨B, hB, huniv⟩ := exists_inverseJetBound (E := ℝ × Vec l × Vec n) m M
  refine ⟨B, hB, ?_⟩
  intro C G h i p ht hq hy
  dsimp only
  let g := witnessAxialChart A (C.index i) G
  let Z := witnessAxialChart A (C.index i) (witnessAxialInverse G)
  let S := fun x : ℝ × Vec l × Vec n ↦ (x.1, x.2.1, Z x)
  let F := fun x : ℝ × Vec l × Vec n ↦ (x.1, x.2.1, x.2.2 + g x)
  change (∀ j, 2 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j F (S p)‖ ≤ M j) →
    ∀ j, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j S p‖ ≤ B
  intro hM
  let I : Vec n →L[ℝ] ℝ × Vec l × Vec n :=
    (0 : Vec n →L[ℝ] ℝ).prod ((0 : Vec n →L[ℝ] Vec l).prod (ContinuousLinearMap.id ℝ _))
  have hI (v : Vec n) : ‖I v‖ = ‖v‖ := by
    change ‖((0 : ℝ), (0 : Vec l), v)‖ = ‖v‖
    simp [Prod.norm_def]
  have hform : F = id + ((I : Vec n → _) ∘ g) := by
    funext x
    change (x.1, x.2.1, x.2.2 + g x) = (x.1 + 0, x.2.1 + 0, x.2.2 + g x)
    simp only [add_zero]
  obtain ⟨hz, _⟩ := witnessAxialInverse_spec h ht (A.param (C.index i) p.2.1) hy
  obtain ⟨hg, _, hdg⟩ := h i (S p) ht hq hz
  change ContDiffAt ℝ ∞ g (S p) at hg
  change ‖fderiv ℝ g (S p)‖ ≤ 1 / 2 at hdg
  have hig : ContDiffAt ℝ ∞ ((I : Vec n → _) ∘ g) (S p) := I.contDiff.contDiffAt.comp _ hg
  have hF : ContDiffAt ℝ ∞ F (S p) := hform ▸ contDiffAt_id.add hig
  apply huniv F S p hF (witnessAxialInverse_substitution h i p ht hq hy).1
  · have ht' : ∀ᶠ x : ℝ × Vec l × Vec n in 𝓝 p, x.1 ∈ Ioo (1 / 3 : ℝ) 3 :=
      continuousAt_fst (isOpen_Ioo.mem_nhds ht)
    have hy' : ∀ᶠ x : ℝ × Vec l × Vec n in 𝓝 p, ‖x.2.2‖ < 2 :=
      continuousAt_snd.snd.norm.eventually_lt continuousAt_const hy
    filter_upwards [ht', hy'] with x hx hx'
    have hz' := (witnessAxialInverse_spec h hx (A.param (C.index i) x.2.1) hx').2
    exact Prod.ext rfl (Prod.ext rfl hz')
  · have hdF : HasFDerivAt F
        (ContinuousLinearMap.id ℝ _ + I.comp (fderiv ℝ g (S p))) (S p) :=
      hform ▸ (hasFDerivAt_id _).add (I.hasFDerivAt.comp _ (hg.differentiableAt (by simp)).hasFDerivAt)
    intro w
    rw [hdF.fderiv]
    change ‖w‖ ≤ 2 * ‖w + I (fderiv ℝ g (S p) w)‖
    have ht' := norm_le_add_norm_add w (I (fderiv ℝ g (S p) w))
    rw [hI] at ht'
    have hd := ((fderiv ℝ g (S p)).le_opNorm w).trans (mul_le_mul_of_nonneg_right hdg (norm_nonneg _))
    linarith only [ht', hd]
  · exact hM

end

end Schauder.Analyticity
