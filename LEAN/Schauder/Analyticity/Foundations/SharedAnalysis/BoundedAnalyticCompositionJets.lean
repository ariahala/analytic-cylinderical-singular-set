import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-! Spatial jets of analytic pointwise composition on bounded continuous fields. -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap Filter Set
open scoped BoundedContinuousFunction ContDiff Topology

noncomputable section

variable {X E F : Type*} [TopologicalSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The spatial evaluation of a lifted analytic map's iterated derivative is
obtained by evaluating the arguments and differentiating the pointwise map. -/
theorem iteratedFDeriv_boundedComp_apply {Φ : (X →ᵇ E) → (X →ᵇ F)} {φ : E → F}
    {B : X →ᵇ E} {x : X} (hΦ : AnalyticAt ℝ Φ B) (hφ : AnalyticAt ℝ φ (B x))
    (hEval : ∀ᶠ Y in 𝓝 B, Φ Y x = φ (Y x)) (j : ℕ) (u : Fin j → X →ᵇ E) :
    (iteratedFDeriv ℝ j Φ B u) x = iteratedFDeriv ℝ j φ (B x) (fun i => u i x) := by
  let evE : (X →ᵇ E) →L[ℝ] E := evalCLM ℝ x
  let evF : (X →ᵇ F) →L[ℝ] F := evalCLM ℝ x
  let s := {a : E | AnalyticAt ℝ φ a}
  have hs : IsOpen s := isOpen_iff_mem_nhds.mpr fun a ha => (show AnalyticAt ℝ φ a from ha).eventually_analyticAt
  have hB : evE B ∈ s := hφ
  have hφs : ContDiffOn ℝ (j : ℕ) φ s := fun a ha => (show AnalyticAt ℝ φ a from ha).contDiffAt.contDiffWithinAt
  have hEq : evF ∘ Φ =ᶠ[𝓝 B] φ ∘ evE := hEval
  have hDeriv := (hEq.iteratedFDeriv ℝ j).eq_of_nhds
  have hRight := evE.iteratedFDerivWithin_comp_right hφs hs.uniqueDiffOn
    (hs.preimage evE.continuous).uniqueDiffOn hB le_rfl
  rw [iteratedFDerivWithin_of_isOpen j (hs.preimage evE.continuous) hB,
    iteratedFDerivWithin_of_isOpen j hs hB] at hRight
  rw [evF.iteratedFDeriv_comp_left (hΦ.contDiffAt (n := (j : ℕ))) le_rfl, hRight] at hDeriv
  exact congrArg (fun M => M u) hDeriv

variable {Z T : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- A pointwise analytic composition preserves analyticity of each spatial
jet evaluated on fixed tangent directions, on the same parameter domain. -/
theorem exists_analyticOnNhd_boundedComp_jet_apply
    (ι : X → T) {s : Set Z} (B : Z → X →ᵇ E) (Y : Z → T → E)
    (J : ∀ j : ℕ, (Fin j → T) → Z → X →ᵇ E)
    (Φ : (X →ᵇ E) → (X →ᵇ F)) (φ : E → F)
    (hB : AnalyticOnNhd ℝ B s) (hBY : ∀ b ∈ s, ∀ x, B b x = Y b (ι x))
    (hY : ∀ b ∈ s, ∀ x, ContDiffAt ℝ ∞ (Y b) (ι x))
    (hJ : ∀ j v, AnalyticOnNhd ℝ (J j v) s)
    (hJY : ∀ j v b, b ∈ s → ∀ x, J j v b x = iteratedFDeriv ℝ j (Y b) (ι x) v)
    (hΦ : ∀ b ∈ s, AnalyticAt ℝ Φ (B b))
    (hφ : ∀ b ∈ s, ∀ x, AnalyticAt ℝ φ (B b x))
    (hEval : ∀ b ∈ s, ∀ x, ∀ᶠ U in 𝓝 (B b), Φ U x = φ (U x))
    (j : ℕ) (v : Fin j → T) :
    ∃ G : Z → X →ᵇ F, AnalyticOnNhd ℝ G s ∧
      ∀ b ∈ s, ∀ x, G b x = iteratedFDeriv ℝ j (φ ∘ Y b) (ι x) v := by
  let U (c : OrderedFinpartition j) (b : Z) :=
    (iteratedFDeriv ℝ c.length Φ (B b)) (fun k => J (c.partSize k) (v ∘ c.emb k) b)
  refine ⟨fun b => ∑ c, U c b, ?_, ?_⟩
  · intro b hb
    apply Finset.analyticAt_fun_sum
    intro c _
    have hΦOn : AnalyticOnNhd ℝ Φ (B '' s) := by
      rintro _ ⟨a, ha, rfl⟩
      exact hΦ a ha
    have hD : AnalyticAt ℝ (iteratedFDeriv ℝ c.length Φ) (B b) :=
      hΦOn.iteratedFDeriv c.length _ (mem_image_of_mem B hb)
    have hArgs : AnalyticAt ℝ (fun b => fun k : Fin c.length => J (c.partSize k) (v ∘ c.emb k) b) b :=
      analyticAt_pi_iff.mpr fun k => hJ (c.partSize k) (v ∘ c.emb k) b hb
    have hPair := (hD.comp (hB b hb)).prod hArgs
    let L := ContinuousLinearMap.id ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin c.length => X →ᵇ E) (X →ᵇ F))
    exact L.analyticAt_uncurry_of_multilinear.comp hPair
  · intro b hb x
    have hcφ : ContDiffAt ℝ (j : ℕ) φ (Y b (ι x)) := (hBY b hb x) ▸ (hφ b hb x).contDiffAt
    have hcY : ContDiffAt ℝ (j : ℕ) (Y b) (ι x) := (hY b hb x).of_le (by simp)
    rw [iteratedFDeriv_comp hcφ hcY le_rfl]
    simp only [sum_apply, FormalMultilinearSeries.taylorComp, FormalMultilinearSeries.compAlongOrderedFinpartition_apply,
      OrderedFinpartition.applyOrderedFinpartition_apply, ftaylorSeries]
    apply Finset.sum_congr rfl
    intro c _
    rw [show U c b x = _ from iteratedFDeriv_boundedComp_apply (hΦ b hb) (hφ b hb x)
      (hEval b hb x) _ _]
    simp only [hBY b hb x, hJY _ _ b hb]

end
end Schauder.Analyticity
