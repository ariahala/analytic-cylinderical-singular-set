import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularRelativeFrameHessian

/-! # The acceleration term of a nonlinear link-frame area variation -/

namespace Schauder.Analyticity

open Filter Matrix
open scoped InnerProductSpace Topology ContDiff

open private hasDerivAt_trace_mul_of_entries from Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularFrameSecondVariation

/-- Subtracting the affine Gram Hessian leaves just the first variation
in the acceleration of the frame. Both areas use the same reference Gram. -/
theorem deriv_deriv_relativeFrameArea_sub_affine {N d : ℕ} (w v : Fin N → ℝ → Vec d) (a : Fin N → Vec d)
    (hw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, HasDerivAt (w i) (v i t) t)
    (hv : ∀ i, HasDerivAt (v i) (a i) 0)
    (hpos : 0 < (gram ℝ (fun i => w i 0)).det) :
    let G := gram ℝ (fun i => w i 0)
    let F := fun i => w i 0
    let H := fun i => v i 0
    let C : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪F i,a j⟫_ℝ + ⟪a i,F j⟫_ℝ
    deriv (deriv (fun t => Real.sqrt (gram ℝ (fun i => w i t)).det / Real.sqrt G.det)) 0 =
      deriv (deriv (fun t : ℝ => Real.sqrt (gram ℝ (fun i => F i+t • H i)).det /
        Real.sqrt G.det)) 0 + (G⁻¹ * C).trace / 2 := by
  intro G F H C
  let g := fun t => gram ℝ (fun i => w i t)
  let b (t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
    fun i j => ⟪w i t,v j t⟫_ℝ + ⟪v i t,w j t⟫_ℝ
  let Q := gram ℝ H
  have hG : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, HasDerivAt (fun s => g s i j) (b t i j) t :=
    hw.mono fun _ h i j => (h i).inner ℝ (h j)
  have hB (i j) : HasDerivAt (fun s => b s i j) ((C + (Q+Q)) i j) 0 := by
    have h := ((hw.self_of_nhds i).inner ℝ (hv j)).add ((hv i).inner ℝ (hw.self_of_nhds j))
    apply h.congr_deriv
    change _ = (⟪F i,a j⟫_ℝ + ⟪a i,F j⟫_ℝ) + (⟪H i,H j⟫_ℝ + ⟪H i,H j⟫_ℝ)
    dsimp only [F,H]
    ring
  have hdet := hasDerivAt_sqrt_det_of_entries hG.self_of_nhds hpos
  have hp : ∀ᶠ t in 𝓝 0, 0 < (g t).det :=
    (hdet.continuousAt.eventually_const_lt (Real.sqrt_pos.mpr hpos)).mono fun _ h => Real.sqrt_pos.mp h
  have hi (i j : Fin N) := hasDerivAt_inverseMatrix_apply_of_entries hG.self_of_nhds hpos.ne' i j
  have ht := hasDerivAt_trace_mul_of_entries hi hB
  have h := (((hdet.mul ht).div_const 2).div_const (Real.sqrt G.det))
  have he : (fun t : ℝ => deriv (fun s => Real.sqrt (g s).det / Real.sqrt G.det) t) =ᶠ[𝓝 0]
      fun t => ((Real.sqrt (g t).det * ((g t)⁻¹ * b t).trace) / 2) / Real.sqrt G.det := by
    filter_upwards [hG,hp] with t hd hp'
    exact ((hasDerivAt_sqrt_det_of_entries hd hp').div_const (Real.sqrt G.det)).deriv
  rw [(h.congr_of_eventuallyEq he).deriv, (hasDerivAt_deriv_relativeAffineFrameArea F H hpos).deriv]
  change _ = ((G⁻¹ * b 0).trace ^ 2 / 4 + (G⁻¹ * Q).trace -
    ((G⁻¹ * b 0)*(G⁻¹ * b 0)).trace/2) + (G⁻¹*C).trace/2
  have hG0 : g 0 = G := rfl
  simp only [hG0,Matrix.neg_mul,Matrix.mul_add,Matrix.trace_add,Matrix.trace_neg,Matrix.mul_assoc]
  have hn : Real.sqrt G.det ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hn]
  ring

end Schauder.Analyticity
