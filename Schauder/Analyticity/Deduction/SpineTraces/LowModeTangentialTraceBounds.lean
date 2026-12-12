import Schauder.Analysis.Holder.CylinderHolderContraction
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationAxialDerivative
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedSummands
import Schauder.Analyticity.Deduction.SpineTraces.TraceFactorialAnalytic
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

/-! # Tangential coordinate estimates for the low-mode spine traces -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Iterated axial differentiation of a field on the cylinder, in the same
coordinate order as `spineCoordinateDeriv` on a fixed-radius slice. -/
noncomputable def cylinderTangentialCoordinateDeriv :
    (m : ℕ) → (Fin m → Fin n) → (Point n → E) → Point n → E
  | 0, _, u => u
  | m + 1, j, u =>
    dirDeriv (tangentDir (j 0)) (cylinderTangentialCoordinateDeriv m (Fin.tail j) u)

private theorem contDiffOn_dirDeriv_infty {D : Set (Point n)} (hD : IsOpen D)
    {u : Point n → E} (hu : ContDiffOn ℝ ∞ u D) (v : Point n) :
    ContDiffOn ℝ ∞ (dirDeriv v u) D := by
  intro p hp
  exact (((hu.contDiffAt (hD.mem_nhds hp)).fderiv_right (m := ∞) (by simp)).clm_apply
    contDiffAt_const).contDiffWithinAt

/-- Axial coordinate differentiation preserves smoothness at positive radius. -/
theorem contDiffOn_cylinderTangentialCoordinateDeriv {D : Set (Point n)} (hD : IsOpen D)
    {u : Point n → E} (hu : ContDiffOn ℝ ∞ u D) (m : ℕ) (j : Fin m → Fin n) :
    ContDiffOn ℝ ∞ (cylinderTangentialCoordinateDeriv m j u) D := by
  induction m with
  | zero => exact hu
  | succ m ih => exact contDiffOn_dirDeriv_infty hD (ih (Fin.tail j)) (tangentDir (j 0))

/-- Coordinate differentiation at positive radius agrees with
differentiating the fixed-radius slice in its Euclidean variables. -/
theorem cylinderTangentialCoordinateDeriv_eq_spineCoordinateDeriv
    {R : ℝ} {u : Point n → E} (hu : ContDiffOn ℝ ∞ u (cylinder n R))
    (m : ℕ) (j : Fin m → Fin n) {p : Point n} (hp : p ∈ cylinder n R) :
    cylinderTangentialCoordinateDeriv m j u p =
      spineCoordinateDeriv m j (fun y => u (p.1, y)) p.2 := by
  have hD : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  induction m generalizing p with
  | zero => cases p; rfl
  | succ m ih =>
    let f := cylinderTangentialCoordinateDeriv m (Fin.tail j) u
    have hf : DifferentiableAt ℝ f p :=
      ((contDiffOn_cylinderTangentialCoordinateDeriv hD hu m (Fin.tail j)).contDiffAt
        (hD.mem_nhds hp)).differentiableAt (by simp)
    have hNear : (fun y => f (p.1, y)) =ᶠ[𝓝 p.2]
        spineCoordinateDeriv m (Fin.tail j) (fun y => u (p.1, y)) := by
      filter_upwards [isOpen_ball.mem_nhds hp.2] with y hy
      exact ih (Fin.tail j) (p := (p.1, y)) ⟨hp.1, hy⟩
    change dirDeriv (tangentDir (j 0)) f p =
      fderiv ℝ (spineCoordinateDeriv m (Fin.tail j) (fun y => u (p.1, y)))
        p.2 (EuclideanSpace.single (j 0) 1)
    rw [← hNear.fderiv_eq]
    exact (fderiv_spine_slice_apply hf _).symm

/-- A fixed directional derivative commutes with the ordered axial
derivatives of a smooth cylinder field. -/
theorem cylinderTangentialCoordinateDeriv_dirDeriv
    {D : Set (Point n)} (hD : IsOpen D) {u : Point n → E}
    (hu : ContDiffOn ℝ ∞ u D) (v : Point n) (m : ℕ) (j : Fin m → Fin n)
    {p : Point n} (hp : p ∈ D) :
    cylinderTangentialCoordinateDeriv m j (dirDeriv v u) p =
      dirDeriv v (cylinderTangentialCoordinateDeriv m j u) p := by
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    let f := cylinderTangentialCoordinateDeriv m (Fin.tail j) u
    let t := tangentDir (j 0)
    have hNear : cylinderTangentialCoordinateDeriv m (Fin.tail j) (dirDeriv v u)
        =ᶠ[𝓝 p] dirDeriv v f := by
      filter_upwards [hD.mem_nhds hp] with q hq
      exact ih (Fin.tail j) hq
    have hf : ContDiffAt ℝ 2 f p :=
      ((contDiffOn_cylinderTangentialCoordinateDeriv hD hu m (Fin.tail j)).contDiffAt
        (hD.mem_nhds hp)).of_le (by simp)
    change fderiv ℝ _ p t = dirDeriv v (dirDeriv t f) p
    rw [hNear.fderiv_eq]
    change dirDeriv t (dirDeriv v f) p = dirDeriv v (dirDeriv t f) p
    rw [dirDeriv_dirDeriv_eq_secondFDeriv hf, dirDeriv_dirDeriv_eq_secondFDeriv hf]
    exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

private theorem cylHolder_dirDeriv_le_cylHolder_cylGradient
    (α : ℝ≥0) (R : ℝ) (u : Point n → E) (i : Fin (n + 1)) :
    cylHolder α R (dirDeriv (coordDir n i) u) ≤ cylHolder α R (cylGradient u) := by
  let P : PiLp 2 (fun _ : Fin (n + 1) => E) →L[ℝ] E := PiLp.proj 2 _ i
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound zero_le_one
    intro x
    simpa only [P, PiLp.proj_apply, one_mul] using PiLp.norm_apply_le x i
  exact cylHolder_comp_contraction_le P hP α R (cylGradient u)

variable {l d s k : ℕ} {Γ : Set (Vec d)}

/-- The mixed norm of the differentiated triple controls the coordinate
derivatives of the degree-one mode and the radial derivative of the
translation mode at the same order, and the translation mode itself
at one higher tangential order. -/
theorem lowModeCoordinateCylHolder_le_of_cylMinimalXOn
    (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ) (m : ℕ) (j : Fin m → Fin n)
    {zH : Point n → LinkSobolev A s} {z₀ : Point n → Vec d}
    {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s} {B : ℝ≥0∞}
    (hz₀ : ContDiffOn ℝ ∞ z₀ (cylinder n R))
    (hz₁ : ContDiffOn ℝ ∞ z₁ (cylinder n R))
    (hX : cylMinimalXOn A k α 1 (cylinder n R)
      (cylinderTangentialCoordinateDeriv m j zH) (cylinderTangentialCoordinateDeriv m j z₀)
      (cylinderTangentialCoordinateDeriv m j z₁) U M H ≤ B) :
    cylHolder α R (fun p => spineCoordinateDeriv m j (fun y => z₁ (p.1, y)) p.2) ≤ B ∧
    cylHolder α R (fun p =>
      spineCoordinateDeriv m j (fun y => dirDeriv (radialDir n) z₀ (p.1, y)) p.2) ≤ B ∧
    ∀ i : Fin n,
      cylHolder α R (fun p => spineCoordinateDeriv (m + 1) (Fin.cons i j)
        (fun y => z₀ (p.1, y)) p.2) ≤ B := by
  have hD : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  obtain ⟨_, _, _, hGrad, _, hB, _, _⟩ := cylMinimalXOn_summands_le A k α R hX
  refine ⟨(cylHolder_congr α R ?_).trans_le hB, ?_, ?_⟩
  · intro p hp
    exact (cylinderTangentialCoordinateDeriv_eq_spineCoordinateDeriv hz₁ m j hp).symm
  · have hRadial := (cylHolder_dirDeriv_le_cylHolder_cylGradient α R
      (cylinderTangentialCoordinateDeriv m j z₀) 0).trans hGrad
    refine (cylHolder_congr α R ?_).trans_le hRadial
    intro p hp
    exact (cylinderTangentialCoordinateDeriv_eq_spineCoordinateDeriv
      (contDiffOn_dirDeriv_infty hD hz₀ (radialDir n)) m j hp).symm.trans
      (cylinderTangentialCoordinateDeriv_dirDeriv hD hz₀ (radialDir n) m j hp)
  · intro i
    have hAxial := (cylHolder_dirDeriv_le_cylHolder_cylGradient α R
      (cylinderTangentialCoordinateDeriv m j z₀) i.succ).trans hGrad
    refine (cylHolder_congr α R ?_).trans_le hAxial
    intro p hp
    refine (cylinderTangentialCoordinateDeriv_eq_spineCoordinateDeriv hz₀
      (m + 1) (Fin.cons i j) hp).symm.trans ?_
    simp only [cylinderTangentialCoordinateDeriv, Fin.cons_zero, Fin.tail_cons, coordDir,
      Fin.cases_succ]

end Schauder.Analyticity
