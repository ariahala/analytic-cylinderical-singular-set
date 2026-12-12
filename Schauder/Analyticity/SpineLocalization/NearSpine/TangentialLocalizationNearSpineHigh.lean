import Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationFixedEstimate
import Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedHighEstimate

/-!
# Near-spine bounds on the normalized high-mode jets
-/

namespace Schauder.Analyticity

open Set
open scoped ContDiff ENNReal NNReal

open private high_section_smul cylSup_comp_lt_top_of_mapsTo cylScaledHolderOn_eq_of_pullback
  from Schauder.Analyticity.SpineLocalization.NearSpine.TangentialLocalizationFixedEstimate

/-- The high-mode fixed-domain estimate on a translated and dilated
half-cylinder, retaining the higher-order Sobolev lifts for patching. -/
theorem exists_nearSpine_high_jet_estimate (l m n s : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (hs : (l : ℝ) / 2 + 2 < (s : ℝ))
    (Γ : Set (Vec (l + 1 + m))) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas l Γ), is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A (l + 1) αsp →
      (α : ℝ) < min 1 αsp →
      ∀ (y₀ : Vec n) {ρ S : ℝ}, 0 < ρ → ‖y₀‖ + ρ ≤ S →
      ∀ (z f : Point n → LinkSobolev A s),
        let T := spineRescale y₀ ρ
        let O := T '' cylinder n 1
        let D := T '' cylinder n (1 / 2)
        let q := fun p : Point n => p.1⁻¹ • z p
        (∀ p ∈ cylinder n S, is_high_link_section A (l + 1) (z p)) →
        ContDiffOn ℝ 2 q (cylinder n S) →
        cylSup S q < ⊤ →
        cylScaledHolderOn α ρ O f < ⊤ →
        (∀ p ∈ cylinder n S, ∃ u : LinkSobolev A (s + 2),
          agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q p) ∧
          has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
            (p.1 • translationOp (l + 1) z p - f p)) →
        ∃ (Q : Point n → LinkSobolev A (s + 2))
          (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ p ∈ D, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
          (∀ p ∈ D, agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) ∧
          cylScaledHolderOn α ρ D Q + cylScaledHolderOn α ρ D G +
            cylScaledHolderOn α ρ D (rSqCylHessian q) ≤
              (C : ℝ≥0∞) * (cylScaledHolderOn α ρ O f + ENNReal.ofReal (ρ⁻¹) * cylSupOn O z) := by
  obtain ⟨C, hC⟩ := exists_minimal_fixed_high_estimate l m n s hl hm hn hs Γ α hα hα₁
  refine ⟨C, ?_⟩
  intro A hA αsp hsp hαsp y₀ ρ S hρ hfit z f T O D q hHigh hq hqB hf hEq
  let zr := fun p => ρ⁻¹ • z (T p)
  let qr := fun p : Point n => p.1⁻¹ • zr p
  have hqr : qr = q ∘ T := by
    funext p
    change p.1⁻¹ • (ρ⁻¹ • z (T p)) = (ρ * p.1)⁻¹ • z (T p)
    rw [smul_smul, mul_inv_rev]
  have hfit₁ : ‖y₀‖ + ρ * 1 ≤ S := by simpa only [mul_one] using hfit
  have hmap : MapsTo T (cylinder n 1) (cylinder n S) :=
    mapsTo_spineRescale_cylinder y₀ hρ hfit₁
  have hmapHalf : MapsTo T (cylinder n (1 / 2)) (cylinder n S) :=
    mapsTo_spineRescale_cylinder y₀ hρ (by linarith only [hfit, hρ])
  have hT : ContDiff ℝ 2 T := by
    change ContDiff ℝ 2 (fun p : Point n => (ρ * p.1, y₀ + ρ • p.2))
    fun_prop
  have hHighr : ∀ p ∈ cylinder n 1, is_high_link_section A (l + 1) (zr p) :=
    fun p hp => high_section_smul A (l + 1) (hHigh (T p) (hmap hp)) ρ⁻¹
  have hqrSmooth : ContDiffOn ℝ 2 qr (cylinder n 1) :=
    hqr.symm ▸ hq.comp hT.contDiffOn hmap
  have hqrBound : cylSup 1 qr < ⊤ :=
    hqr.symm ▸ cylSup_comp_lt_top_of_mapsTo hmap q hqB
  have hfr : cylHolder α 1 (f ∘ T) < ⊤ := by
    rw [cylHolder_spineRescale y₀ hρ]
    exact hf
  have hEqr := high_jacobi_equation_spineRescale A (l + 1) y₀ z f hρ hfit₁ hq hEq
  obtain ⟨Qr, Gr, hQr, hGr, hEst⟩ :=
    hC A hA αsp hsp hαsp zr (f ∘ T) hHighr hqrSmooth hqrBound hfr hEqr
  have hInv : Function.LeftInverse (Function.invFun T) T :=
    Function.leftInverse_invFun (spineRescale_injective y₀ hρ)
  let Q := Qr ∘ Function.invFun T
  let G := Gr ∘ Function.invFun T
  have hQ (p : Point n) : Q (T p) = Qr p := congrArg Qr (hInv p)
  have hG (p : Point n) : G (T p) = Gr p := congrArg Gr (hInv p)
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hgrad : EqOn (rCylGradient qr) (rCylGradient q ∘ T) (cylinder n (1 / 2)) := by
    intro p hp
    rw [hqr]
    exact rCylGradient_spineRescale y₀ hρ.ne'
      ((hq.contDiffAt (hOpen.mem_nhds (hmapHalf hp))).differentiableAt (by norm_num))
  have hhess : EqOn (rSqCylHessian qr) (rSqCylHessian q ∘ T) (cylinder n (1 / 2)) := by
    intro p hp
    rw [hqr]
    exact rSqCylHessian_spineRescale y₀ hρ.ne' (hq.contDiffAt (hOpen.mem_nhds (hmapHalf hp)))
  refine ⟨Q, G, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    rw [hQ]
    have h := hQr p hp
    change agrees_at_lower_order A (show s ≤ s + 2 by omega) (Qr p) (qr p) at h
    rwa [congrFun hqr p] at h
  · rintro _ ⟨p, hp, rfl⟩
    rw [hG]
    have hg : rCylGradient qr p = rCylGradient q (T p) := hgrad hp
    have h := hGr p hp
    change agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (Gr p) (rCylGradient qr p) at h
    rwa [hg] at h
  · have hqEq : EqOn Qr (Q ∘ T) (cylinder n (1 / 2)) := fun p _ => (hQ p).symm
    have hgEq : EqOn Gr (G ∘ T) (cylinder n (1 / 2)) := fun p _ => (hG p).symm
    have hzSup : cylSup 1 zr = ENNReal.ofReal (ρ⁻¹) * cylSupOn O z := by
      change cylSup 1 (fun p => ρ⁻¹ • (z ∘ T) p) = _
      rw [cylSup_smul, cylSup_spineRescale y₀ hρ, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    rw [cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hqEq,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hgEq,
      cylScaledHolderOn_eq_of_pullback y₀ hρ α _ hhess, ← cylHolder_spineRescale y₀ hρ, ← hzSup]
    exact hEst

end Schauder.Analyticity
