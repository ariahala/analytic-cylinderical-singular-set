import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationHessian

/-! # Independent translation speeds in the adapted cone frame -/

namespace Schauder.Analyticity

open scoped InnerProductSpace

open private simonModelTranslationDensity_sq from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationHessian

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

/-- The translation block in the split model frame, before combination with
other horizontal velocities. Its value uses the spherical normal projection
of each independent radial or axial translation speed. -/
theorem hasDerivAt_deriv_simonModelTranslationAdaptedFrame
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (a : Point n →L[ℝ] Vec d) :
    let S := (splitCoords d n).symm
    let θ := (A.param i x).val
    let D := fderiv ℝ (fun y => (A.param i y).val) x
    let F : Fin (n+1) ⊕ Fin l → Vec (d+n) := Sum.elim
      (fun j => S ((coordDir n j).1 • θ,(coordDir n j).2)) (fun b => S (D (EuclideanSpace.single b 1),0))
    let H : Fin (n+1) ⊕ Fin l → Vec (d+n) := Sum.elim (fun j => S (a (coordDir n j),0)) (fun _ => 0)
    HasDerivAt (deriv (fun s : ℝ =>
      Real.sqrt (Matrix.gram ℝ (fun j => F j+s • H j)).det / Real.sqrt (Matrix.gram ℝ F).det))
      (∑ j, ‖(sphericalNormalFiber Γ (A.param i x)).starProjection (a (coordDir n j))‖^2) 0 := by
  intro S θ D F H
  let v : ℝ → NormalSection Γ := fun _ => 0
  let raw (s : ℝ) := simonSliceEuclideanJetDensity A v (k := l+1) rfl i x 0 (s • a) 0 0 0 0
  have heq (s : ℝ) : raw s = Real.sqrt (Matrix.gram ℝ (fun j => F j+s • H j)).det := by
    have h := simonModelTranslationDensity_sq A hs v rfl (k := l+1) rfl i x (s • a)
    have hframe : (Sum.elim
        (fun j => S ((s • a) (coordDir n j) + (coordDir n j).1 • θ,(coordDir n j).2))
        (fun b : Fin l => S (D (EuclideanSpace.single b 1),0))) = fun j => F j + s • H j := by
      funext j
      cases j with
      | inl j =>
        simp only [F,H,Sum.elim_inl,← map_smul,← map_add,Prod.smul_mk,Prod.mk_add_mk,
          smul_zero,add_zero,smul_apply]
        exact congrArg (fun z => S (z,(coordDir n j).2)) (add_comm _ _)
      | inr b => simp [F,H]
    change raw s ^ 2 = (Matrix.gram ℝ _).det at h
    rw [hframe] at h
    rw [← h, Real.sqrt_sq (show 0 ≤ raw s from Real.sqrt_nonneg _)]
  have hzero := heq 0
  simp only [raw,zero_smul,add_zero] at hzero
  rw [zero_smul ℝ a] at hzero
  rw [simonSliceEuclideanJetDensity_zero_eq_linkChartDensity hs v rfl n (k := l+1) rfl i hx] at hzero
  have hd := hasDerivAt_deriv_simonModelTranslationDensity A hs v rfl (k := l+1) rfl i hx a
  change HasDerivAt (deriv (fun s => raw s / _)) _ 0 at hd
  simpa only [heq,hzero] using hd

end
end Schauder.Analyticity
