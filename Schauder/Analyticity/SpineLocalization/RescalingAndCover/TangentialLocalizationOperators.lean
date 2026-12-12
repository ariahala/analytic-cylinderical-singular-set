import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalization

/-!
# Spinal rescaling of the model operators

The same radial drift identity covers both low-mode drifts. The factor
in front of the pulled-back solution can be chosen independently of the
dilation, so the two different solution scalings use the same result.
-/

namespace Schauder.Analyticity

open Filter
open scoped BigOperators ContDiff

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem hasFDerivAt_spineRescale (y₀ : Vec n) (ρ : ℝ) (p : Point n) :
    HasFDerivAt (spineRescale y₀ ρ) (ρ • ContinuousLinearMap.id ℝ (Point n)) p := by
  have h := ((hasFDerivAt_id (𝕜 := ℝ) p).const_smul ρ).const_add ((0, y₀) : Point n)
  convert h using 1
  funext x
  apply Prod.ext
  · change ρ * x.1 = 0 + ρ * x.1
    rw [zero_add]
  · rfl

/-- First derivatives of an amplitude-scaled pullback under spinal dilation. -/
theorem dirDeriv_spineRescale_smul (y₀ : Vec n) (ρ a : ℝ) {u : Point n → E}
    {p : Point n} (hu : DifferentiableAt ℝ u (spineRescale y₀ ρ p)) (v : Point n) :
    dirDeriv v (fun q => a • u (spineRescale y₀ ρ q)) p =
      (a * ρ) • dirDeriv v u (spineRescale y₀ ρ p) := by
  have h := (hu.hasFDerivAt.comp p (hasFDerivAt_spineRescale y₀ ρ p)).const_smul a
  change fderiv ℝ (a • (u ∘ spineRescale y₀ ρ)) p v =
    (a * ρ) • fderiv ℝ u (spineRescale y₀ ρ p) v
  rw [h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul]

/-- Second derivatives of an amplitude-scaled pullback under spinal dilation. -/
theorem dirDeriv_dirDeriv_spineRescale_smul (y₀ : Vec n) (ρ a : ℝ) {u : Point n → E}
    {p : Point n} (hu : ContDiffAt ℝ 2 u (spineRescale y₀ ρ p)) (v w : Point n) :
    dirDeriv v (dirDeriv w (fun q => a • u (spineRescale y₀ ρ q))) p =
      (a * ρ ^ 2) • dirDeriv v (dirDeriv w u) (spineRescale y₀ ρ p) := by
  let T := spineRescale y₀ ρ
  have hT : ContinuousAt T p := (hasFDerivAt_spineRescale y₀ ρ p).continuousAt
  have hU : ∀ᶠ q in nhds (T p), ContDiffAt ℝ 2 u q := hu.eventually (by norm_num)
  have hnear : (dirDeriv w (fun q => a • u (T q))) =ᶠ[nhds p]
      fun q => (a * ρ) • dirDeriv w u (T q) :=
    (hT.eventually hU).mono fun q hq =>
      dirDeriv_spineRescale_smul y₀ ρ a (hq.differentiableAt (by norm_num)) w
  have hD : DifferentiableAt ℝ (dirDeriv w u) (T p) :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  calc
    _ = dirDeriv v (fun q => (a * ρ) • dirDeriv w u (T q)) p := by
      exact congrArg (fun L : Point n →L[ℝ] E => L v) hnear.fderiv_eq
    _ = _ := by
      rw [dirDeriv_spineRescale_smul y₀ ρ (a * ρ) hD]
      ring_nf

private theorem modelOp_spineRescale_smul (c : ℝ) (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) (a : ℝ) {u : Point n → E} {p : Point n} (hp : p.1 ≠ 0)
    (hu : ContDiffAt ℝ 2 u (spineRescale y₀ ρ p)) :
    let z := fun q => a • u (spineRescale y₀ ρ q)
    let q := spineRescale y₀ ρ p
    let D₂ := fun (f : Point n → E) v x => dirDeriv v (dirDeriv v f) x
    D₂ z (radialDir n) p + (c / p.1) • dirDeriv (radialDir n) z p +
      ∑ i : Fin n, D₂ z (tangentDir i) p =
      (a * ρ ^ 2) •
        (D₂ u (radialDir n) q + (c / q.1) • dirDeriv (radialDir n) u q +
          ∑ i : Fin n, D₂ u (tangentDir i) q) := by
  dsimp only
  simp only [dirDeriv_dirDeriv_spineRescale_smul y₀ ρ a hu,
    dirDeriv_spineRescale_smul y₀ ρ a (hu.differentiableAt (by norm_num)),
    smul_add, Finset.smul_sum, smul_smul]
  have hc : c / p.1 * (a * ρ) = a * ρ ^ 2 * (c / (spineRescale y₀ ρ p).1) := by
    change c / p.1 * (a * ρ) = a * ρ ^ 2 * (c / (ρ * p.1))
    field_simp [hρ, hp]
  rw [hc]

/-- The translation block commutes with spinal dilation after multiplying
the pulled-back forcing by the scalar dictated by the amplitude. -/
theorem translationOp_spineRescale_smul (k : ℕ) (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) (a : ℝ) {u : Point n → E} {p : Point n} (hp : p.1 ≠ 0)
    (hu : ContDiffAt ℝ 2 u (spineRescale y₀ ρ p)) :
    translationOp k (fun q => a • u (spineRescale y₀ ρ q)) p =
      (a * ρ ^ 2) • translationOp k u (spineRescale y₀ ρ p) :=
  modelOp_spineRescale_smul ((k : ℝ) - 1) y₀ hρ a hp hu

/-- The degree-one block has the same second-order homogeneity and its own
radial coefficient. With unit amplitude the factor is `ρ²`. -/
theorem degreeOneOp_spineRescale_smul (k : ℕ) (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) (a : ℝ) {u : Point n → E} {p : Point n} (hp : p.1 ≠ 0)
    (hu : ContDiffAt ℝ 2 u (spineRescale y₀ ρ p)) :
    degreeOneOp k (fun q => a • u (spineRescale y₀ ρ q)) p =
      (a * ρ ^ 2) • degreeOneOp k u (spineRescale y₀ ρ p) :=
  modelOp_spineRescale_smul ((k : ℝ) + 1) y₀ hρ a hp hu

/-- In the translation block the normalization `ρ⁻¹ z₀` pulls back
the forcing without changing its amplitude. -/
theorem translationOp_spineRescale_eq_source (k : ℕ) (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) {u f : Point n → E} {p : Point n} (hp : p.1 ≠ 0)
    (hu : ContDiffAt ℝ 2 u (spineRescale y₀ ρ p))
    (hEq : let q := spineRescale y₀ ρ p
      translationOp k u q = q.1⁻¹ • f q) :
    translationOp k (fun q => ρ⁻¹ • u (spineRescale y₀ ρ q)) p =
      p.1⁻¹ • f (spineRescale y₀ ρ p) := by
  rw [translationOp_spineRescale_smul k y₀ hρ ρ⁻¹ hp hu, hEq, smul_smul]
  congr 1
  change ρ⁻¹ * ρ ^ 2 * (ρ * p.1)⁻¹ = p.1⁻¹
  field_simp [hρ, hp]

/-- The degree-one block pulls back the forcing without changing its
amplitude when the solution is pulled back without a prefactor. -/
theorem degreeOneOp_spineRescale_eq_source (k : ℕ) (y₀ : Vec n) {ρ : ℝ}
    (hρ : ρ ≠ 0) {u f : Point n → E} {p : Point n} (hp : p.1 ≠ 0)
    (hu : ContDiffAt ℝ 2 u (spineRescale y₀ ρ p))
    (hEq : let q := spineRescale y₀ ρ p
      degreeOneOp k u q = (q.1 ^ 2)⁻¹ • f q) :
    degreeOneOp k (u ∘ spineRescale y₀ ρ) p =
      (p.1 ^ 2)⁻¹ • f (spineRescale y₀ ρ p) := by
  have h := degreeOneOp_spineRescale_smul k y₀ hρ 1 hp hu
  simp only [one_smul, one_mul] at h
  change degreeOneOp k (fun q => u (spineRescale y₀ ρ q)) p = _
  rw [h, hEq, smul_smul]
  congr 1
  change ρ ^ 2 * ((ρ * p.1) ^ 2)⁻¹ = (p.1 ^ 2)⁻¹
  field_simp [hρ, hp]

end

end Schauder.Analyticity
