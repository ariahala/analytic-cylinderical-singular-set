import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelDensity

/-! # Smoothness of the reference Simon frame -/

namespace Schauder.Analyticity

open ContinuousLinearMap Set
open scoped ContDiff

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At the zero jet the Euclidean frame is given by the reference chart,
its angular differential, and the identity in the axial coordinates. -/
theorem simonSliceEuclideanJetFrame_zero_apply
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (n : ℕ) (hk : k = l + 1) (i : Fin A.count) (x : Vec l) (j : Fin (k+n)) :
    let u := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
    simonSliceEuclideanJetFrame A v hk i x (0 : E) (0 : Point n →L[ℝ] Vec d) 0 0 0 0 j =
      (splitCoords d n).symm
        (u.1.1 • (A.param i x).val + fderiv ℝ (fun y => (A.param i y).val) x u.2, u.1.2) := by
  have hΘ (y : Vec l) : linkDirection (v 0) (A.param i y) = (A.param i y).val := by
    simp [hv₀, linkDirection, hsphere (A.param i y)]
  simp only [simonSliceEuclideanJetFrame, simonSliceBaseTangent, simonSliceAngularTangent,
    zero_apply, map_zero, zero_add, add_zero, Prod.mk_add_mk, hΘ]

/-- The entire zero-jet frame is spatially smooth on the reference chart. -/
theorem contDiffOn_simonSliceEuclideanJetFrame_zero
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (n : ℕ) (hk : k = l + 1) (i : Fin A.count) :
    ContDiffOn ℝ ∞
      (fun x => simonSliceEuclideanJetFrame A v hk i x (0 : E)
        (0 : Point n →L[ℝ] Vec d) 0 0 0 0) (A.param i).source := by
  let f (x : Vec l) := (A.param i x).val
  have hf : ContDiffOn ℝ ∞ f (A.param i).source :=
    contDiffOn_infty.mpr (fun m => A.smooth_param i m)
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f) (A.param i).source :=
    hf.fderiv_of_isOpen (A.param i).open_source (m := ∞) (by simp)
  refine contDiffOn_pi.mpr fun j => ?_
  let u := simonEuclideanChartCoords n hk (EuclideanSpace.single j 1)
  have h := ((hf.const_smul u.1.1).add (hd.clm_apply (contDiffOn_const (c := u.2)))).prodMk
    (contDiffOn_const (c := u.1.2))
  refine ((splitCoords d n).symm.toContinuousLinearMap.contDiff.comp_contDiffOn h).congr ?_
  intro x _
  exact simonSliceEuclideanJetFrame_zero_apply hsphere v hv₀ n hk i x j

end Schauder.Analyticity
