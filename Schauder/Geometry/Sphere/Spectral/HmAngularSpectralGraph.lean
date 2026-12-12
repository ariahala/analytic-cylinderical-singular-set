import Schauder.Geometry.Sphere.Spectral.HmAngularTraceHighRange

/-! The actual completed harmonic-map angular graph is diagonal in the high basis. -/

namespace Schauder

open scoped InnerProductSpace

/-- On the given completed Sobolev domain, the angular chart equation is
equivalent to the shifted eigenvalue equation in every high coefficient. -/
theorem has_hm_angular_image_iff_eigenjet_coefficients
    (P : LinkAtlas 2 hmSphere) {ι : Type*} (b : HilbertBasis ι ℝ (HmSobolev P 0))
    (μ : ι → ℝ) (hb : ∀ i, b i ∈ hmHighEigenjets P (μ i)) {s : ℕ}
    (u : HmSobolev P (s + 2)) (v : HmSobolev P s) :
    has_hm_angular_image P u v ↔ ∀ i,
      ⟪(b i).val, hmLowerJet P (Nat.zero_le s) v.val⟫_ℝ =
        μ i * ⟪(b i).val, hmLowerJet P (Nat.zero_le (s + 2)) u.val⟫_ℝ := by
  constructor
  · intro h i
    exact inner_hmAngularImage_of_eigenjet P h (hb i)
  · intro h
    obtain ⟨A, hA, hSymm⟩ := P.exists_hmHighAngularValueCLM
    let U := lowerHmSobolevCLM P (show 2 ≤ s + 2 by omega) u
    let V := lowerHmSobolevCLM P (Nat.zero_le s) v
    apply (has_hm_angular_image_iff_lower_orders P u v).mpr
    apply (hA U V).mpr
    apply b.repr.injective
    apply lp.ext
    funext i
    simp only [HilbertBasis.repr_apply_apply]
    change ⟪(b i).val, (A U).val⟫_ℝ = ⟪(b i).val, V.val⟫_ℝ
    obtain ⟨w, hw, hgraph⟩ := hb i
    have hpair := hSymm w U
    rw [(hA _ _).mp hgraph, hw] at hpair
    change ⟪μ i • (b i).val, hmLowerJet P (Nat.zero_le 2) U.val⟫_ℝ = _ at hpair
    rw [real_inner_smul_left] at hpair
    have hu : hmLowerJet P (Nat.zero_le 2) U.val =
        hmLowerJet P (Nat.zero_le (s + 2)) u.val := by
      dsimp only [U]
      rw [lowerHmSobolevCLM_val, hmLowerJet_lowerHmLowerJet]
    rw [hu] at hpair
    exact hpair.symm.trans (h i).symm

end Schauder
