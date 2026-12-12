import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevProduct
import Schauder.Geometry.Link.Sobolev.LinkSchwartzChartCoverBound

/-! # Reassemble chartwise bilinear expressions in the link Sobolev norm -/

namespace Schauder

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal SchwartzMap Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A smooth normal section represented on each chart of a finite cover by
the same finite list of weighted products of input components has its
global Sobolev norm bounded by the two input norms. The coefficients,
coordinate maps, and cutoffs are fixed before the input sections. -/
theorem LinkAtlas.exists_norm_sq_smoothLinkSobolev_le_of_chart_component_products
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ)
    (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    {k : ℕ} (i : Fin k → Fin A.count) (x : Fin k → Vec l) (r : Fin k → ℝ)
    (hsource : ∀ b, closedBall (x b) (r b) ⊆ (A.param (i b)).source)
    (hcover : ∀ θ : Γ, ∃ b, θ ∈ A.param (i b) '' ball (x b) (r b))
    (K : Fin k → Set (Vec l)) (hK : ∀ b, IsCompact (K b)) (hKsource : ∀ b, K b ⊆ (A.param (i b)).source)
    (χ : Fin k → 𝓢(Vec l, ℂ)) (hχ : ∀ b, tsupport (χ b) ⊆ K b)
    {I : Type*} [Fintype I] (c : Fin k → I → 𝓢(Vec l, ℂ))
    (L₁ L₂ : Fin k → I → ComplexVec d →L[ℂ] ℂ)
    (L : Fin k → I → ℂ →L[ℂ] ComplexVec d) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u₁ u₂ w : SmoothNormalSection A)
      (z₁ z₂ : Fin k → 𝓢(Vec l, ComplexVec d)),
      (∀ b p, z₁ b p = χ b p • euclideanOfReal (u₁.val (A.param (i b) p)).val) →
      (∀ b p, z₂ b p = χ b p • euclideanOfReal (u₂.val (A.param (i b) p)).val) →
      (∀ b p, p ∈ ball (x b) (r b) →
        (fun q => ∑ j : I, L b j (c b j q * (L₁ b j (z₁ b q) * L₂ b j (z₂ b q)))) =ᶠ[𝓝 p]
          fun q => euclideanOfReal (w.val (A.param (i b) q)).val) →
      ‖smoothLinkSobolev A hsphere s w‖ ^ 2 ≤
        B * ‖smoothLinkSobolev A hsphere s u₁‖ ^ 2 * ‖smoothLinkSobolev A hsphere s u₂‖ ^ 2 := by
  classical
  obtain ⟨G,hG,hGlobal⟩ :=
    A.exists_norm_sq_smoothLinkSobolev_le_of_schwartz_chart_cover hsphere s i x r hsource hcover
  choose C hC hLocal using fun (b : Fin k) (j : I) =>
    A.exists_norm_sobolev_chart_cutoff_coefficient_product_le hsphere (i b) s hs
      (hK b) (hKsource b) (χ b) (hχ b) (L₁ b j) (L₂ b j) (L b j)
  let D (b : Fin k) := ∑ j : I, C b j * ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (c b j)‖
  let B := G * ∑ b : Fin k, (D b) ^ 2
  refine ⟨B,mul_nonneg hG (Finset.sum_nonneg fun _ _ => sq_nonneg _),?_⟩
  intro u₁ u₂ w z₁ z₂ hz₁ hz₂ hw
  let v₁ := smoothLinkSobolev A hsphere s u₁
  let v₂ := smoothLinkSobolev A hsphere s u₂
  choose z hRep hNorm using fun (b : Fin k) (j : I) =>
    hLocal b j u₁ u₂ v₁.val v₂.val (ae_smoothLinkSobolev A hsphere u₁)
      (ae_smoothLinkSobolev A hsphere u₂) (z₁ b) (z₂ b) (hz₁ b) (hz₂ b) (c b j)
  let Z (b : Fin k) : 𝓢(Vec l, ComplexVec d) := ∑ j : I, z b j
  have hGerm (b : Fin k) (p : Vec l) (hp : p ∈ ball (x b) (r b)) :
      (⇑(Z b) : Vec l → ComplexVec d) =ᶠ[𝓝 p] fun q => euclideanOfReal (w.val (A.param (i b) q)).val := by
    have hpoint : (⇑(Z b) : Vec l → ComplexVec d) =ᶠ[𝓝 p]
        fun q => ∑ j : I, L b j (c b j q * (L₁ b j (z₁ b q) * L₂ b j (z₂ b q))) :=
      Eventually.of_forall fun q => by simp only [Z, sum_apply, hRep]
    exact hpoint.trans (hw b p hp)
  have hZ (b : Fin k) : ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (Z b)‖ ≤ D b * ‖v₁‖ * ‖v₂‖ := by
    dsimp only [Z, D]
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hNorm b j)
  have hSq (b : Fin k) : ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (Z b)‖ ^ 2 ≤
      (D b) ^ 2 * ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hZ b) 2
  calc
    ‖smoothLinkSobolev A hsphere s w‖ ^ 2 ≤ G * ∑ b, ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (Z b)‖ ^ 2 :=
      hGlobal w Z hGerm
    _ ≤ G * ∑ b, (D b) ^ 2 * ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hSq b) hG
    _ = _ := by dsimp only [B, v₁, v₂]; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

end Schauder
