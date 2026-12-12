import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationFullFlux

/-! # The affine and quadratic terms in the normalized physical balance -/
namespace Schauder.Analyticity
open Filter Metric Module Set
open scoped InnerProductSpace Topology
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1600000

/-- Differentiate the full conically weighted current after decomposing it into
its constant, linear, and Taylor terms on a neighborhood of the base point. -/
theorem scaled_translation_balance_of_affine_moment {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {p : Point n} (hp : 0 < p.1) (hl : 0 < l) (hk : k = l+1)
    (u : Point n → X) (du : Fin (n+1) → X) (hu : DifferentiableAt ℝ u p)
    (hdu : ∀ j, du j = p.1 • dirDeriv (coordDir n j) u p)
    (C : Fin (n+1) → Point n → ℝ) (c : Fin (n+1) → ℝ)
    (L : Fin (n+1) → X →L[ℝ] ℝ) (M : Fin (n+1) → X → ℝ)
    (hM : ∀ j, DifferentiableAt ℝ (M j) (u p))
    (hC : ∀ j, C j =ᶠ[𝓝 p] fun q => q.1^l * (c j + L j (u q) + M j (u q))) :
    (∑ j, dirDeriv (coordDir n j) (C j) p) / p.1^(k-2) =
      ((l:ℝ) * (c 0 + L 0 (u p)) + ∑ j, L j (du j)) +
        simonScaledEulerFlux (k-1) M (fun _ => 0) (u p,du) := by
  let N (j : Fin (n+1)) (x : X) := c j + L j x + M j x
  have hN (j) : HasFDerivAt (N j) (L j + fderiv ℝ (M j) (u p)) (u p) :=
    (((L j).hasFDerivAt.const_add (c j)).add (hM j).hasFDerivAt)
  rw [scaled_weighted_divergence_eq_radial_add hp hl hk C (fun j q => N j (u q)) hC
    (fun j => (hN j).differentiableAt.comp p hu)]
  have hh := simonScaledEulerFlux_eq_currentBalance (k-1) N (fun _ => 0) u hu
    (fun j => (hN j).differentiableAt)
  rw [show (fun j => p.1 • dirDeriv (coordDir n j) u p) = du from funext (fun j => (hdu j).symm)] at hh
  simp only [simonScaledEulerFlux,sub_zero,smul_eq_mul,show k-1=l by omega,Function.comp_def,
    (hN _).fderiv,add_apply,Finset.sum_add_distrib] at hh ⊢
  rw [← hh]
  dsimp only [N]
  ring

open private physicalTranslationValueCoefficient_eq_zero
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceTaylorBalance

/-- Reassemble the standard tests of the full physical balance. The Gram
pairing of the scaled center operator cancels its linear part. -/
theorem translationSource_eq_gram_of_balance (D : AnnularChartCover A) (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k=l+1) (hl : 0<l)
    (hc : is_minimal_cone_link A) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (p : Point n) (q : Fin (finrank ℝ (Vec d)) → ℝ)
    (h : ∀ i, let w := stdOrthonormalBasis ℝ (Vec d) i
      (∑ j : Fin (n+1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk a b H w 0 0 j.succ) p) /
        p.1^(k-2) = ⟪w,simonTranslationGramOperator A hs (p.1 • translationOp k a p)⟫_ℝ + q i) :
    simonTranslationSource A hs D v hk hl hc a b H p = simonTranslationDivergenceGram A hs hl hc q := by
  let x := p.1 • translationOp k a p
  let E := stdOrthonormalBasis ℝ (Vec d)
  let G := simonTranslationGramEquiv A hs hl hc
  have hre : ∑ i, ⟪E i,G x⟫_ℝ • E i = G x := by
    simpa only [OrthonormalBasis.repr_apply_apply] using E.sum_repr (G x)
  rw [simonTranslationSource,simonTranslationDivergenceGram_apply]
  simp only [simonJacobiCurrentVector,simonPhysicalTestedBalance,physicalTranslationValueCoefficient_eq_zero,
    sub_zero,h,add_smul,Finset.sum_add_distrib]
  change x - G.symm ((∑ i, ⟪E i,G x⟫_ℝ • E i) + ∑ i, q i • E i) = -G.symm (∑ i, q i • E i)
  rw [hre,map_add,G.symm_apply_apply]
  abel

end
end Schauder.Analyticity
