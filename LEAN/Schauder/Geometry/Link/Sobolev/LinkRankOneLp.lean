import Schauder.Geometry.Link.Sobolev.LinkSobolevOperator

namespace Schauder

open Filter MeasureTheory
open scoped InnerProductSpace

/-- Bounded measurable rank-one multiplication on L², with its pointwise realization. -/
theorem exists_lpRankOneCLM {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure α}
    (B : α → E) (hB : Measurable B) (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ p, ‖B p‖ ≤ C) :
    ∃ T : Lp E 2 μ →L[ℝ] Lp E 2 μ, ∀ f : Lp E 2 μ,
      ∀ᵐ p ∂μ, T f p = ⟪B p, f p⟫_ℝ • B p := by
  let K (p : α) (x : E) : E := ⟪B p, x⟫_ℝ • B p
  have hK (p : α) (x : E) : ‖K p x‖ ≤ (C * C) * ‖x‖ := by
    calc
      ‖K p x‖ = ‖⟪B p, x⟫_ℝ‖ * ‖B p‖ := norm_smul _ _
      _ ≤ (‖B p‖ * ‖x‖) * ‖B p‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = (‖B p‖ * ‖B p‖) * ‖x‖ := by ring
      _ ≤ (C * C) * ‖x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (hbound p) (hbound p) (norm_nonneg _) hC) (norm_nonneg _)
  have hBae : AEStronglyMeasurable B μ := hB.aestronglyMeasurable
  have hmem (f : Lp E 2 μ) : MemLp (fun p => K p (f p)) 2 μ := by
    have hf : AEStronglyMeasurable (⇑f) μ := Lp.aestronglyMeasurable f
    have hi : AEStronglyMeasurable (fun p => ⟪B p, f p⟫_ℝ) μ := hBae.inner hf
    have hm : AEStronglyMeasurable (fun p => K p (f p)) μ := hi.smul hBae
    have hmajor : MemLp (fun p => (C * C) * ‖f p‖) 2 μ := by
      change MemLp ((C * C) • (fun p => ‖f p‖)) 2 μ
      exact (Lp.memLp f).norm.const_smul (C * C)
    exact hmajor.mono' hm (Eventually.of_forall fun p => hK p (f p))
  let M (f : Lp E 2 μ) : Lp E 2 μ := (hmem f).toLp _
  have hM (f : Lp E 2 μ) : ∀ᵐ p ∂μ, M f p = K p (f p) :=
    (hmem f).coeFn_toLp
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := M
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [hM (f + g), hM f, hM g, Lp.coeFn_add f g,
          Lp.coeFn_add (M f) (M g)] with p hfg hf hg hin hout
        change M (f + g) p = (M f + M g) p
        rw [hfg, hout]
        simp only [Pi.add_apply] at hin ⊢
        rw [hin, hf, hg]
        simp only [K, inner_add_right, add_smul]
      map_smul' := by
        intro c f
        apply Lp.ext
        filter_upwards [hM (c • f), hM f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (M f)] with p hcf hf hin hout
        change M (c • f) p = (c • M f) p
        rw [hcf, hout]
        simp only [Pi.smul_apply] at hin ⊢
        rw [hin, hf]
        simp [K, inner_smul_right, smul_smul] }
  have hnorm (f : Lp E 2 μ) : ‖L f‖ ≤ (C * C) * ‖f‖ := by
    change ‖M f‖ ≤ (C * C) * ‖f‖
    have hle : ∀ᵐ p ∂μ, ‖M f p‖ ≤ ‖((C * C) • f) p‖ := by
      filter_upwards [hM f, Lp.coeFn_smul (C * C) f] with p hp hsmul
      rw [hp, hsmul]
      simpa only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hC hC)] using hK p (f p)
    have hn : ‖M f‖ ≤ ‖(C * C) • f‖ := by
      first
      | exact Lp.norm_le_norm_of_ae_le hle
      | exact?
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC hC)] using hn
  exact ⟨L.mkContinuous (C * C) hnorm, hM⟩

end Schauder
