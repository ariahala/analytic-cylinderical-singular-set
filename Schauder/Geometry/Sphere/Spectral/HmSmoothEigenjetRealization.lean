import Schauder.Geometry.Sphere.Spectral.HmSmoothHighHilbertBasis
import Schauder.Geometry.Sphere.Spectral.HmAngularGraphCoefficients
import Schauder.Geometry.Sphere.Sobolev.HmSmoothSobolevRealization

/-! Smooth spherical eigenjets represent the same section at all Sobolev orders. -/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

/-- A smooth high eigenjet has coherent lifts at every order, with the
same pointwise representative and the actual shifted angular graph. -/
theorem exists_coherent_hmSobolev_of_mem_hmSmoothEigenjets
    (P : LinkAtlas 2 hmSphere) {μ : ℝ} {b : HmSobolev P 0}
    (hb : b ∈ hmSmoothEigenjets P μ) :
    ∃ (J : (s : ℕ) → HmSobolev P s) (U : hmSphere → Vec 3),
      J 0 = b ∧
      (∀ θ, ⟪U θ, θ.val⟫_ℝ = 0) ∧
      (∀ (i : Fin P.count) (m : ℕ),
        ContDiffOn ℝ m (fun p => U ((P.param i) p)) (P.param i).source) ∧
      (∀ s (t : LinkJetIndex P s), ∀ᵐ p ∂(volume : Measure (Vec 2)),
        ((J s).val t) p = hmWeightedJet P U t p) ∧
      (∀ r s (h : r ≤ s), lowerHmSobolevCLM P h (J s) = J r) ∧
      ∀ s, has_hm_angular_image P (J (s + 2)) (μ • J s) := by
  obtain ⟨v, U, hvalue, hgraph, htan, hsmooth, hrep⟩ := hb
  obtain ⟨T, hTrep, hTlower⟩ := exists_coherent_smoothHmTangentSobolev P U htan hsmooth
  have hTv : (T 2).val = v.val := by
    apply PiLp.ext
    intro t
    apply Lp.ext
    filter_upwards [hTrep 2 t, hrep t] with p h₁ h₂
    exact h₁.trans h₂.symm
  have hLower (r s : ℕ) (h : r ≤ s) : hmLowerJet P h (T s).val = (T r).val := by
    rw [← lowerHmTangentSobolevCLM_val, hTlower]
  have hTb : (T 0).val = b.val := by
    rw [← hLower 0 2 (Nat.zero_le 2), hTv, hvalue]
  have hHigh (s : ℕ) : (T s).val ∈ hmHighSobolevSubspace P s := by
    refine ⟨(T s).property, ?_⟩
    change hmLowerJet P (Nat.zero_le s) (T s).val ∈ (Submodule.span ℝ (hmLowJets P))ᗮ
    rw [hLower, hTb]
    have hb0 := b.property.2
    change hmLowerJet P (Nat.zero_le 0) b.val ∈ (Submodule.span ℝ (hmLowJets P))ᗮ at hb0
    have hid : hmLowerJet P (Nat.zero_le 0) b.val = b.val := by
      apply PiLp.ext
      rintro ⟨j, i, a⟩
      rfl
    rwa [hid] at hb0
  let J (s : ℕ) : HmSobolev P s := ⟨(T s).val, hHigh s⟩
  have hJ₀ : J 0 = b := Subtype.ext hTb
  have hJ₂ : J 2 = v := Subtype.ext hTv
  have hCoherent (r s : ℕ) (h : r ≤ s) : lowerHmSobolevCLM P h (J s) = J r := by
    apply Subtype.ext
    rw [lowerHmSobolevCLM_val]
    exact hLower r s h
  refine ⟨J, U, hJ₀, htan, hsmooth, hTrep, hCoherent, fun s => ?_⟩
  apply (has_hm_angular_image_iff_lower_orders P _ _).mpr
  rw [map_smul, hCoherent, hCoherent, hJ₂, hJ₀]
  exact hgraph

end Schauder
