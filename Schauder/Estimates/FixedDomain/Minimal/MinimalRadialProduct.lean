import Schauder.Analysis.Calculus.CoordinateProductHessian
import Schauder.Estimates.Exceptional.ExceptionalModeSumBounds
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

/-! Cylinder derivatives of height obtained by multiplying a normalized section by the radius. -/

namespace Schauder

open Set Filter
open scoped Topology ContDiff

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Insert a value into the radial coordinate of a cylinder array. -/
def radialArrayCLM (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    E →L[ℝ] PiLp 2 (fun _ : Fin (n + 1) => E) := by
  let L : E →ₗ[ℝ] PiLp 2 (fun _ : Fin (n + 1) => E) :=
    { toFun := fun x => PiLp.single (β := fun _ : Fin (n + 1) => E) 2 0 x
      map_add' := by intro x y; apply PiLp.ext; intro i; by_cases hi : i = 0 <;> simp [hi]
      map_smul' := by intro a x; apply PiLp.ext; intro i; by_cases hi : i = 0 <;> simp [hi] }
  exact L.mkContinuous 1 fun x => by
    change ‖PiLp.single (β := fun _ : Fin (n + 1) => E) 2 0 x‖ ≤ _
    simp

@[simp]
theorem radialArrayCLM_apply (v : E) (i : Fin (n + 1)) :
    radialArrayCLM n E v i = if i = 0 then v else 0 := by
  change PiLp.single (β := fun _ : Fin (n + 1) => E) 2 0 v i = _
  by_cases hi : i = 0 <;> simp [hi]

theorem norm_radialArrayCLM_le (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ‖radialArrayCLM n E‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖PiLp.single (β := fun _ : Fin (n + 1) => E) 2 0 v‖ ≤ 1 * ‖v‖
  simp

private theorem first_coordDir (i : Fin (n + 1)) : (coordDir n i).1 = if i = 0 then 1 else 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coordDir, radialDir]
  · simp [coordDir, tangentDir]

private theorem dirDeriv_eq_of_eqOn_open {u v : Point n → E} {S : Set (Point n)}
    (hS : IsOpen S) (h : EqOn u v S) {p : Point n} (hp : p ∈ S) (w : Point n) :
    dirDeriv w u p = dirDeriv w v p := by
  have he : u =ᶠ[𝓝 p] v := by filter_upwards [hS.mem_nhds hp] with x hx; exact h hx
  exact congrArg (fun L : Point n →L[ℝ] E => L w) he.fderiv_eq

/-- First and weighted second cylinder derivatives of the product `r q`. -/
theorem cylinder_jets_eq_of_radial_smul {z q : Point n → E} {S : Set (Point n)}
    (hS : IsOpen S) (hq : ContDiffOn ℝ 2 q S)
    (hz : EqOn z (fun p => p.1 • q p) S) {p : Point n} (hp : p ∈ S) :
    cylGradient z p = rCylGradient q p + radialArrayCLM n E (q p) ∧
    weightedHessian z p =
      rSqCylHessian q p +
        radialArrayCLM n (PiLp 2 (fun _ : Fin (n + 1) => E)) (rCylGradient q p) +
        mapCoordinateArrayCLM (Fin (n + 1)) (radialArrayCLM n E) (rCylGradient q p) := by
  let ℓ : Point n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  let w (p : Point n) := ℓ p • q p
  have hqAt : ContDiffAt ℝ 2 q p := hq.contDiffAt (hS.mem_nhds hp)
  have hwAt : ContDiffAt ℝ 2 w p := ℓ.contDiff.contDiffAt.smul hqAt
  have he (v : Point n) (x : Point n) (hx : x ∈ S) :
      dirDeriv v z x = dirDeriv v w x := dirDeriv_eq_of_eqOn_open hS hz hx v
  constructor
  · apply PiLp.ext
    intro i
    change dirDeriv (coordDir n i) z p = p.1 • dirDeriv (coordDir n i) q p +
      radialArrayCLM n E (q p) i
    rw [he _ _ hp]
    have h := ℓ.hasFDerivAt.smul (hqAt.differentiableAt (by norm_num)).hasFDerivAt
    change HasFDerivAt w (ℓ p • fderiv ℝ q p + ℓ.smulRight (q p)) p at h
    rw [dirDeriv, h.fderiv]
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, radialArrayCLM_apply]
    change _ + (coordDir n i).1 • q p = _
    rw [first_coordDir]
    by_cases hi : i = 0 <;> simp [hi, ℓ, dirDeriv]
  · apply PiLp.ext
    intro i
    apply PiLp.ext
    intro j
    let a := coordDir n i
    let b := coordDir n j
    have he₂ : dirDeriv a (dirDeriv b z) p = dirDeriv a (dirDeriv b w) p :=
      dirDeriv_eq_of_eqOn_open hS (fun x hx => he b x hx) hp a
    have h := coordinateProduct_weighted_hessian ℓ q p a b hqAt
    change p.1 • fderiv ℝ (fderiv ℝ q) p a b =
      fderiv ℝ (fderiv ℝ w) p a b - a.1 • dirDeriv b q p - b.1 • dirDeriv a q p at h
    have hs : dirDeriv a (dirDeriv b w) p =
        p.1 • dirDeriv a (dirDeriv b q) p + a.1 • dirDeriv b q p + b.1 • dirDeriv a q p := by
      rw [dirDeriv_dirDeriv_eq_secondFDeriv hwAt, dirDeriv_dirDeriv_eq_secondFDeriv hqAt, h]
      abel
    change p.1 • dirDeriv a (dirDeriv b z) p =
      p.1 • (p.1 • dirDeriv a (dirDeriv b q) p) +
        radialArrayCLM n _ (rCylGradient q p) i j +
        mapCoordinateArrayCLM _ (radialArrayCLM n E) (rCylGradient q p) i j
    rw [he₂, hs]
    simp only [smul_add, radialArrayCLM_apply, mapCoordinateArrayCLM_apply]
    change _ = _ +
      ((if i = 0 then rCylGradient q p else 0) : PiLp 2 (fun _ : Fin (n + 1) => E)) j +
      (if j = 0 then rCylGradient q p i else 0)
    dsimp only [a, b]
    simp only [first_coordDir]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [hi, hj, rCylGradient, cylGradient, PiLp.smul_apply]

end

end Schauder
