import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationWeakJetLimit
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedMixed

/-! Passing the paired high-mode jets and their tensor equations to a limit. -/

namespace Schauder.Analyticity

open Filter Set
open scoped ENNReal NNReal Topology

open private fstL2 sndL2 from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedMixed

variable {l d n s : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 300000 in
/-- Strong pointwise convergence of the base jets and uniform mixed Hölder
bounds yield the angular witnesses and bounds for the limiting section. -/
theorem exists_angularBlocks_of_tendsto_base_jets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (α : ℝ≥0) (R : ℝ) (B : ℝ≥0)
    (z : ℕ → Point n → LinkSobolev A s) (z₀ : Point n → LinkSobolev A s)
    (U : ℕ → Point n → LinkTensorSobolev A 1 s)
    (M : ℕ → Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : ℕ → Point n → LinkTensorSobolev A 2 s)
    (hBlocks : ∀ j p, p ∈ cylinder n R → has_cone_angular_blocks A hs (z j)
      (fun x => x.1⁻¹ • z j x) p (U j p) (M j p) (H j p))
    (hq : ∀ p ∈ cylinder n R, Tendsto (fun j => p.1⁻¹ • z j p) atTop (𝓝 (p.1⁻¹ • z₀ p)))
    (hG : ∀ p ∈ cylinder n R, Tendsto (fun j => cylGradient (z j) p) atTop (𝓝 (cylGradient z₀ p)))
    (hJ : ∀ p ∈ cylinder n R,
      Tendsto (fun j => weightedHessian (z j) p) atTop (𝓝 (weightedHessian z₀ p)))
    (hA : ∀ j, (cylHolder α R fun p => WithLp.toLp 2 (cylGradient (z j) p, U j p)) ≤ (B : ℝ≥0∞))
    (hB : ∀ j, (cylHolder α R fun p => WithLp.toLp 2 (weightedHessian (z j) p,
      WithLp.toLp 2 (M j p, WithLp.toLp 2 (M j p, H j p)))) ≤ (B : ℝ≥0∞)) :
    ∃ (U₀ : Point n → LinkTensorSobolev A 1 s)
      (M₀ : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
      (H₀ : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R, has_cone_angular_blocks A hs z₀ (fun x => x.1⁻¹ • z₀ x) p
        (U₀ p) (M₀ p) (H₀ p)) ∧
      (cylHolder α R fun p => WithLp.toLp 2 (cylGradient z₀ p, U₀ p)) ≤ ((B + B : ℝ≥0) : ℝ≥0∞) ∧
      (cylHolder α R fun p => WithLp.toLp 2 (weightedHessian z₀ p,
        WithLp.toLp 2 (M₀ p, WithLp.toLp 2 (M₀ p, H₀ p)))) ≤ ((B + B : ℝ≥0) : ℝ≥0∞) := by
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  let : CompleteSpace (LinkTensorSobolev A 1 s) :=
    (isClosed_closure : IsClosed (linkTensorSobolevSubspace A 1 s : Set (LinkTensorJetL2 A 1 s))).completeSpace_coe
  let : CompleteSpace (LinkTensorSobolev A 2 s) :=
    (isClosed_closure : IsClosed (linkTensorSobolevSubspace A 2 s : Set (LinkTensorJetL2 A 2 s))).completeSpace_coe
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A s)) :=
    PiLp.normedSpace 2 ℝ (fun _ : Fin (n + 1) => LinkSobolev A s)
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) =>
      PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A s))) :=
    PiLp.normedSpace 2 ℝ (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A s))
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)) :=
    PiLp.normedSpace 2 ℝ (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)
  let L := hyperfilter ℕ
  have hL : (L : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  let G (j : ℕ) (p : Point n) := WithLp.toLp 2 (cylGradient (z j) p, U j p)
  let J (j : ℕ) (p : Point n) := WithLp.toLp 2 (weightedHessian (z j) p,
    WithLp.toLp 2 (M j p, WithLp.toLp 2 (M j p, H j p)))
  obtain ⟨G₀, hG₀, hGbound⟩ := exists_weakJetTendsto_cylHolder_le L α R G B hA
  obtain ⟨J₀, hJ₀, hJbound⟩ := exists_weakJetTendsto_cylHolder_le L α R J B hB
  let U₀ := fun p => sndL2 (G₀ p)
  let M₀ := fun p => fstL2 (sndL2 (J₀ p))
  let H₀ := fun p => sndL2 (sndL2 (sndL2 (J₀ p)))
  have hGbase (p : Point n) (hp : p ∈ cylinder n R) : fstL2 (G₀ p) = cylGradient z₀ p :=
    ((hG₀ p hp).clm fstL2).eq_of_eventuallyEq (.of_tendsto ((hG p hp).mono_left hL)) (Eventually.of_forall fun _ => rfl)
  have hJbase (p : Point n) (hp : p ∈ cylinder n R) : fstL2 (J₀ p) = weightedHessian z₀ p :=
    ((hJ₀ p hp).clm fstL2).eq_of_eventuallyEq (.of_tendsto ((hJ p hp).mono_left hL)) (Eventually.of_forall fun _ => rfl)
  have hM₀ (p : Point n) (hp : p ∈ cylinder n R) : WeakJetTendsto (fun j => M j p) (L : Filter ℕ) (M₀ p) :=
    ((hJ₀ p hp).clm sndL2).clm fstL2
  have hM' (p : Point n) (hp : p ∈ cylinder n R) : fstL2 (sndL2 (sndL2 (J₀ p))) = M₀ p :=
    ((((hJ₀ p hp).clm sndL2).clm sndL2).clm fstL2).eq_of_eventuallyEq (hM₀ p hp)
      (Eventually.of_forall fun _ => rfl)
  refine ⟨U₀, M₀, H₀, ?_, ?_, ?_⟩
  · intro p hp
    have hDir (i : Fin (n + 1)) : WeakJetTendsto (fun j => dirDeriv (coordDir n i) (z j) p)
        (L : Filter ℕ) (dirDeriv (coordDir n i) z₀ p) := by
      let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) => LinkSobolev A s) i
      exact (WeakJetTendsto.of_tendsto ((hG p hp).mono_left hL)).clm P
    exact has_cone_angular_blocks_of_weakJetTendsto A hsphere hs (L : Filter ℕ) p
      (Eventually.of_forall fun j => hBlocks j p hp) (.of_tendsto ((hq p hp).mono_left hL)) hDir (hDir 0)
      ((hG₀ p hp).clm sndL2) (hM₀ p hp) ((((hJ₀ p hp).clm sndL2).clm sndL2).clm sndL2)
  · refine (cylHolder_congr α R (v := G₀) ?_).trans_le hGbound
    intro p hp
    change WithLp.toLp 2 (cylGradient z₀ p, U₀ p) = G₀ p
    rw [← hGbase p hp]
    rfl
  · refine (cylHolder_congr α R (v := J₀) ?_).trans_le hJbound
    intro p hp
    change WithLp.toLp 2 (weightedHessian z₀ p,
      WithLp.toLp 2 (M₀ p, WithLp.toLp 2 (M₀ p, H₀ p))) = J₀ p
    rw [← hJbase p hp]
    nth_rw 2 [← hM' p hp]
    rfl

end Schauder.Analyticity
