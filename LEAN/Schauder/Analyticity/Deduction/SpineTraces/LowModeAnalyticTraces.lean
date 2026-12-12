import Schauder.Analyticity.Deduction.SpineTraces.CylinderGradientSpineTraceBounds
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Analyticity.Deduction.SpineTraces.LowModeTangentialTraceBounds
import Schauder.Analyticity.Deduction.SpineTraces.TraceFromTangentialHolderJets

/-! # Analytic low-mode traces from the mixed factorial estimate -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private theorem contDiffOn_fixedRadiusSlice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R r : ℝ} {f : Point n → E}
    (hf : ContDiffOn ℝ ∞ f (cylinder n R)) (hr : r ∈ Ioo 0 R) :
    ContDiffOn ℝ ∞ (fun y => f (r, y)) (ball 0 R) := by
  have hPair : ContDiff ℝ ∞ (fun y : Vec n => (r, y)) := contDiff_const.prodMk contDiff_id
  exact hf.comp hPair.contDiffOn fun _ hy => ⟨hr, hy⟩

/-- The coordinate factorial estimate in the mixed cylinder norm makes the
translation mode, its radial derivative, and the degree-one mode analytic
at their actual radial traces on the spine. The translation itself uses the
gradient estimate at one lower tangential order. -/
theorem analytic_lowModeTraces_of_factorial_cylMinimalXOn
    (A : LinkAtlas l Γ) (k : ℕ) {α : ℝ≥0} {R C L : ℝ}
    (hR : 0 < R) (hα : 0 < α) (hα₁ : α ≤ 1) (hC : 0 ≤ C) (hL : 1 ≤ L)
    {zH : Point n → LinkSobolev A s}
    {z₀ : Point n → Vec d} {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {t₀ tᵣ : Vec n → Vec d} {t₁ : Vec n → ↥(linkDegreeOneSubspace A k)}
    (hz₀ : ContDiffOn ℝ ∞ z₀ (cylinder n R))
    (hz₁ : ContDiffOn ℝ ∞ z₁ (cylinder n R))
    (ht₀ : ∀ y ∈ ball 0 R, Tendsto (fun r => z₀ (r, y)) (𝓝[Ioo 0 R] 0) (𝓝 (t₀ y)))
    (htᵣ : ∀ y ∈ ball 0 R,
      Tendsto (fun r => dirDeriv (radialDir n) z₀ (r, y)) (𝓝[Ioo 0 R] 0) (𝓝 (tᵣ y)))
    (ht₁ : ∀ y ∈ ball 0 R, Tendsto (fun r => z₁ (r, y)) (𝓝[Ioo 0 R] 0) (𝓝 (t₁ y)))
    (hX : ∀ (m : ℕ) (j : Fin m → Fin n),
      ∃ (U : Point n → LinkTensorSobolev A 1 s)
        (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
        (H : Point n → LinkTensorSobolev A 2 s),
        cylMinimalXOn A k α 1 (cylinder n R)
          (cylinderTangentialCoordinateDeriv m j zH) (cylinderTangentialCoordinateDeriv m j z₀)
          (cylinderTangentialCoordinateDeriv m j z₁) U M H ≤
            ENNReal.ofReal (C * L ^ m * (m.factorial : ℝ))) :
    AnalyticOnNhd ℝ t₀ (ball 0 R) ∧
      AnalyticOnNhd ℝ tᵣ (ball 0 R) ∧ AnalyticOnNhd ℝ t₁ (ball 0 R) := by
  let B (m : ℕ) := C * L ^ m * (m.factorial : ℝ)
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hB (m : ℕ) : 0 ≤ B m :=
    mul_nonneg (mul_nonneg hC (pow_nonneg hLpos.le _)) (Nat.cast_nonneg _)
  have hCoord (m : ℕ) (j : Fin m → Fin n) :
      cylHolder α R (fun p => spineCoordinateDeriv m j (fun y => z₁ (p.1, y)) p.2) ≤
        ENNReal.ofReal (B m) ∧
      cylHolder α R (fun p =>
        spineCoordinateDeriv m j (fun y => dirDeriv (radialDir n) z₀ (p.1, y)) p.2) ≤
        ENNReal.ofReal (B m) ∧
      ∀ i : Fin n,
        cylHolder α R (fun p => spineCoordinateDeriv (m + 1) (Fin.cons i j)
          (fun y => z₀ (p.1, y)) p.2) ≤ ENNReal.ofReal (B m) := by
    obtain ⟨U, M, H, h⟩ := hX m j
    exact lowModeCoordinateCylHolder_le_of_cylMinimalXOn A k α R m j hz₀ hz₁ h
  obtain ⟨U, M, H, hX₀⟩ := hX 0 Fin.elim0
  have hGrad : cylHolder α R (cylGradient z₀) ≤ ENNReal.ofReal (B 0) :=
    (cylMinimalXOn_summands_le A k α R hX₀).2.2.2.1
  have hSup := cylSup_lt_top_of_cylHolder_lt_top (hGrad.trans_lt ENNReal.ofReal_lt_top)
  have hZeroth : cylHolder α R z₀ < ⊤ :=
    (cylHolder_lt_top_and_tendstoUniformlyOn_of_cylGradient hR hα₁
      (hz₀.of_le (by simp)) hSup ht₀).1
  let Bcenter : ℕ → ℝ := fun
    | 0 => (cylHolder α R z₀).toReal
    | m + 1 => B m
  have hBcenter (m : ℕ) : 0 ≤ Bcenter m := by
    cases m with
    | zero => exact ENNReal.toReal_nonneg
    | succ m => exact hB m
  have hRadialSmooth : ContDiffOn ℝ ∞ (dirDeriv (radialDir n) z₀) (cylinder n R) := by
    have hD : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
    intro p hp
    exact (((hz₀.contDiffAt (hD.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  refine ⟨?_, ?_, ?_⟩
  · apply analyticOnNhd_of_spineCoordinateCylHolder_factorial (C := C) hR hα hLpos
      (fun _ => contDiffOn_fixedRadiusSlice hz₀) ht₀ Bcenter hBcenter
    · intro m j
      cases m with
      | zero =>
        change cylHolder α R z₀ ≤ ENNReal.ofReal (cylHolder α R z₀).toReal
        exact le_of_eq (ENNReal.ofReal_toReal hZeroth.ne).symm
      | succ m =>
        simpa only [Fin.cons_self_tail] using (hCoord m (Fin.tail j)).2.2 (j 0)
    · intro m hm
      obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      have hPow : L ^ a ≤ L ^ (a + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg hLpos.le _) hL
      have hFac : (a.factorial : ℝ) ≤ ((a + 1).factorial : ℝ) := by
        exact_mod_cast Nat.monotone_factorial (Nat.le_succ a)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPow hC) hFac (Nat.cast_nonneg _)
        (mul_nonneg hC (pow_nonneg hLpos.le _))
  · exact analyticOnNhd_of_spineCoordinateCylHolder_factorial (C := C) hR hα hLpos
      (fun _ => contDiffOn_fixedRadiusSlice hRadialSmooth) htᵣ B hB
      (fun m j => (hCoord m j).2.1) (fun _ _ => le_rfl)
  · exact analyticOnNhd_of_spineCoordinateCylHolder_factorial (C := C) hR hα hLpos
      (fun _ => contDiffOn_fixedRadiusSlice hz₁) ht₁ B hB
      (fun m j => (hCoord m j).1) (fun _ _ => le_rfl)

end Schauder.Analyticity
