import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularFrameSecondVariation

/-! # Second derivative of relative Gram area in chart coordinates -/

namespace Schauder.Analyticity

open Filter
open scoped Topology InnerProductSpace

open private hasDerivAt_trace_mul_of_entries from Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularFrameSecondVariation

/-- The Hessian of relative area along an affine frame variation. The inverse Gram
matrix contracts the indices in arbitrary regular coordinates. -/
theorem hasDerivAt_deriv_relativeAffineFrameArea {N D : ℕ} (F H : Fin N → Vec D)
    (hF : 0 < (Matrix.gram ℝ F).det) :
    let G := Matrix.gram ℝ F
    let K : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪F i,H j⟫_ℝ + ⟪H i,F j⟫_ℝ
    let S := G⁻¹ * K
    HasDerivAt (deriv (fun t : ℝ =>
      Real.sqrt (Matrix.gram ℝ (fun i => F i + t • H i)).det / Real.sqrt G.det))
      (S.trace ^ 2 / 4 + (G⁻¹ * Matrix.gram ℝ H).trace - (S*S).trace / 2) 0 := by
  intro G K S
  let w (t : ℝ) (i : Fin N) := F i + t • H i
  let g (t : ℝ) := Matrix.gram ℝ (w t)
  let b (t : ℝ) : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪w t i,H j⟫_ℝ + ⟪H i,w t j⟫_ℝ
  let Q := Matrix.gram ℝ H
  have hw (t : ℝ) (i : Fin N) : HasDerivAt (fun s => w s i) (H i) t := by
    simpa [w] using ((hasDerivAt_id t).smul_const (H i)).const_add (F i)
  have hg (t : ℝ) (i j : Fin N) : HasDerivAt (fun s => g s i j) (b t i j) t :=
    (hw t i).inner ℝ (hw t j)
  have hb (i j : Fin N) : HasDerivAt (fun s => b s i j) ((Q+Q) i j) 0 := by
    have h₁ := (hw 0 i).inner ℝ (hasDerivAt_const 0 (H j))
    have h₂ := (hasDerivAt_const 0 (H i)).inner ℝ (hw 0 j)
    simpa only [Pi.add_apply,inner_zero_left,inner_zero_right,add_zero,zero_add,Matrix.add_apply,
      Matrix.gram_apply,Q,b] using! h₁.add h₂
  have hg₀ : g 0 = G := by simp [g,w,G]
  have hb₀ : b 0 = K := by ext i j; simp [b,w,K]
  have hp : 0 < (g 0).det := hg₀.symm ▸ hF
  have hd := hasDerivAt_sqrt_det_of_entries (hg 0) hp
  have hpos : ∀ᶠ t in 𝓝 (0:ℝ), 0 < (g t).det := by
    have he := hd.continuousAt.eventually_const_lt (Real.sqrt_pos.mpr hp)
    exact he.mono fun _ h => Real.sqrt_pos.mp h
  have hi (i j : Fin N) := hasDerivAt_inverseMatrix_apply_of_entries (hg 0) hp.ne' i j
  have ht := hasDerivAt_trace_mul_of_entries hi hb
  have h := (((hd.mul ht).div_const 2).div_const (Real.sqrt G.det))
  apply (h.congr_of_eventuallyEq _).congr_deriv
  · simp only [hg₀,hb₀,Matrix.neg_mul,Matrix.mul_add,Matrix.trace_add,Matrix.trace_neg,
      Matrix.mul_assoc]
    dsimp only [S,Q]
    simp only [Matrix.mul_assoc]
    have hn : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.mpr hF).ne'
    field_simp [hn]
    ring
  · filter_upwards [hpos] with t ht
    exact ((hasDerivAt_sqrt_det_of_entries (hg t) ht).div_const (Real.sqrt G.det)).deriv

end Schauder.Analyticity
