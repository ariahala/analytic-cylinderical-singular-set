import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSourceBounds
import Schauder.Analyticity.Deduction.SpineTraces.LowModeTangentialTraceBounds
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationSourceDerivative

/-! # Endpoint representatives of coordinate jets for finite axial differences -/

namespace Schauder.Analyticity

open Metric Set TauCeti
open scoped NNReal ENNReal Topology ContDiff
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {R S : ℝ}

theorem cylinderTangentialCoordinateDeriv_eq_iteratedFDeriv {u : Point n → E}
    (hu : ContDiffOn ℝ ∞ u (cylinder n S)) (m : ℕ) (j : Fin m → Fin n) {p : Point n}
    (hp : p ∈ cylinder n S) :
    cylinderTangentialCoordinateDeriv m j u p =
      iteratedFDeriv ℝ m u p (fun i => tangentDir (j i)) := by
  have ho : IsOpen (cylinder n S) := isOpen_Ioo.prod isOpen_ball
  induction m generalizing p with
  | zero => rfl
  | succ m ih =>
    let v (i : Fin (m+1)) := tangentDir (j i)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ m u) p :=
      ((hu.contDiffAt (ho.mem_nhds hp)).iteratedFDeriv_right (m := 1)
        (by simp)).differentiableAt one_ne_zero
    have he : cylinderTangentialCoordinateDeriv m (Fin.tail j) u =ᶠ[𝓝 p]
        fun x => iteratedFDeriv ℝ m u x (Fin.tail v) :=
      Filter.mem_of_superset (ho.mem_nhds hp) fun x hx => ih (Fin.tail j) hx
    rw [hdiff.iteratedFDeriv_succ_apply_left' (m := v)]
    exact congrArg (fun L : Point n →L[ℝ] E => L (v 0)) he.fderiv_eq

/-- In the induction step, a difference of any proper subword costs at most the
known Hölder bound for that word with one additional coordinate. -/
theorem cylHolder_tangentialDiffQuot_coordinateDeriv_le {u : Point n → E}
    (hu : ContDiffOn ℝ ∞ u (cylinder n S)) (m : ℕ) (j : Fin m → Fin n) (i : Fin n)
    {α : ℝ≥0} {t : ℝ} (ht : t ≠ 0) (hfit : ‖t • EuclideanSpace.single i (1:ℝ)‖ + R ≤ S)
    (h : cylHolder α S (cylinderTangentialCoordinateDeriv (m+1) (Fin.cons i j) u) < ⊤) :
    cylHolder α R (tangentialDiffQuot t (EuclideanSpace.single i (1:ℝ))
      (cylinderTangentialCoordinateDeriv m j u)) ≤
      2*cylHolder α S (cylinderTangentialCoordinateDeriv (m+1) (Fin.cons i j) u) := by
  apply cylHolder_tangentialDiffQuot_le_of_hasAxialDerivativeOn α ht _ hfit _ h
  intro p hp
  let g := cylinderTangentialCoordinateDeriv m j u
  have ho : IsOpen (cylinder n S) := isOpen_Ioo.prod isOpen_ball
  have hg : DifferentiableAt ℝ g p :=
    ((contDiffOn_cylinderTangentialCoordinateDeriv ho hu m j).contDiffAt
      (ho.mem_nhds hp)).differentiableAt (by simp)
  have hp₀ : spineRescale ((0:ℝ) • EuclideanSpace.single i (1:ℝ)) 1 p = p := by
    simp [spineRescale]
  have hp' : HasDerivAt (fun a : ℝ => spineRescale (a • EuclideanSpace.single i (1:ℝ)) 1 p)
      (tangentDir i) 0 := by
    have hy : HasDerivAt (fun a : ℝ => a • EuclideanSpace.single i (1:ℝ) + p.2)
        (EuclideanSpace.single i (1:ℝ)) 0 := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const
        (EuclideanSpace.single i (1:ℝ))).add_const p.2)
    simpa only [spineRescale,one_mul,one_smul,tangentDir] using
      (hasDerivAt_const (0:ℝ) p.1).prodMk hy
  have hg' : DifferentiableAt ℝ g (spineRescale ((0:ℝ) • EuclideanSpace.single i (1:ℝ)) 1 p) := by
    rwa [hp₀]
  have hh := hg'.hasFDerivAt.comp_hasDerivAt 0 hp'
  simpa only [hp₀,Function.comp_def,cylinderTangentialCoordinateDeriv,Fin.cons_zero,Fin.tail_cons,
    dirDeriv,g] using hh

end
end Schauder.Analyticity
