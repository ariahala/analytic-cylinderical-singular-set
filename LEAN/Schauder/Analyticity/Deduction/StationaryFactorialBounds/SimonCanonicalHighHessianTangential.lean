import Schauder.Analyticity.Deduction.SpineTraces.LowModeTangentialTraceBounds
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorDerivative
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetric

/-! # Exact high angular identities after tangential differentiation -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private theorem contDiffOn_highFixedRadiusSlice {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R r : ℝ} {f : Point n → E}
    (hf : ContDiffOn ℝ ∞ f (cylinder n R)) (hr : r ∈ Ioo 0 R) :
    ContDiffOn ℝ ∞ (fun y => f (r, y)) (ball 0 R) := by
  have hPair : ContDiff ℝ ∞ (fun y : Vec n => (r, y)) := contDiff_const.prodMk contDiff_id
  exact hf.comp hPair.contDiffOn fun _ hy => ⟨hr, hy⟩

private theorem cylinderTangentialCoordinateDeriv_eq_sliceIteratedFDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ} {f : Point n → E}
    (hf : ContDiffOn ℝ ∞ f (cylinder n R)) (m : ℕ) (j : Fin m → Fin n)
    {p : Point n} (hp : p ∈ cylinder n R) :
    cylinderTangentialCoordinateDeriv m j f p =
      iteratedFDeriv ℝ m (fun y => f (p.1, y)) p.2 (fun i => EuclideanSpace.single (j i) 1) :=
  (cylinderTangentialCoordinateDeriv_eq_spineCoordinateDeriv hf m j hp).trans
    (iteratedFDeriv_apply_spine_coordinate_vectors isOpen_ball
      (contDiffOn_highFixedRadiusSlice hf hp.1) m j hp.2).symm

/-- Every tangential coordinate word preserves the exact lower-order
projection of the normalized height and the exact angular Hessian with
its radial metric term. Smoothness of the angular tensor follows from its
identity in terms of the two smooth fields. -/
theorem exactHighAngularHessian_cylinderTangentialCoordinateDeriv
    (A : LinkAtlas l Γ) (hsphere : ∀ a : Γ, ‖a.val‖ = 1)
    {R : ℝ} {z : Point n → LinkSobolev A s}
    {Q : Point n → LinkSobolev A (s + 2)} {H : Point n → LinkTensorSobolev A 2 s}
    (hz : ContDiffOn ℝ ∞ z (cylinder n R)) (hQ : ContDiffOn ℝ ∞ Q (cylinder n R))
    (hLower : ∀ p ∈ cylinder n R,
      lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q p) = p.1⁻¹ • z p)
    (hHessian : ∀ p ∈ cylinder n R,
      H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) z p))
    (m : ℕ) (j : Fin m → Fin n) {p : Point n} (hp : p ∈ cylinder n R) :
    let Z := cylinderTangentialCoordinateDeriv m j z
    let Qm := cylinderTangentialCoordinateDeriv m j Q
    let Hm := cylinderTangentialCoordinateDeriv m j H
    lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Qm p) = p.1⁻¹ • Z p ∧
      Hm p = linkTensorDerivativeCLM A hsphere 2 s (Qm p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) Z p) := by
  intro Z Qm Hm
  let Dr := dirDeriv (radialDir n) z
  let L := lowerLinkSobolevCLM A (show s ≤ s + 2 by omega)
  let T := linkTensorDerivativeCLM A hsphere 2 s
  let G := metricLinkTensorCLM A hsphere s
  let fZ (y : Vec n) := z (p.1, y)
  let fQ (y : Vec n) := Q (p.1, y)
  let fR (y : Vec n) := Dr (p.1, y)
  let fH (y : Vec n) := H (p.1, y)
  let w (i : Fin m) : Vec n := EuclideanSpace.single (j i) 1
  have hD : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hDr : ContDiffOn ℝ ∞ Dr (cylinder n R) := by
    intro x hx
    exact (((hz.contDiffAt (hD.mem_nhds hx)).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const).contDiffWithinAt
  have hSmoothH : ContDiffOn ℝ ∞ H (cylinder n R) :=
    ((T.contDiff.comp_contDiffOn hQ).add (G.contDiff.comp_contDiffOn hDr)).congr hHessian
  have hZAt : ContDiffAt ℝ ∞ fZ p.2 :=
    (contDiffOn_highFixedRadiusSlice hz hp.1).contDiffAt (isOpen_ball.mem_nhds hp.2)
  have hQAt : ContDiffAt ℝ ∞ fQ p.2 :=
    (contDiffOn_highFixedRadiusSlice hQ hp.1).contDiffAt (isOpen_ball.mem_nhds hp.2)
  have hRAt : ContDiffAt ℝ ∞ fR p.2 :=
    (contDiffOn_highFixedRadiusSlice hDr hp.1).contDiffAt (isOpen_ball.mem_nhds hp.2)
  have hZjet : Z p = iteratedFDeriv ℝ m fZ p.2 w :=
    cylinderTangentialCoordinateDeriv_eq_sliceIteratedFDeriv hz m j hp
  have hQjet : Qm p = iteratedFDeriv ℝ m fQ p.2 w :=
    cylinderTangentialCoordinateDeriv_eq_sliceIteratedFDeriv hQ m j hp
  have hRjet : iteratedFDeriv ℝ m fR p.2 w = dirDeriv (radialDir n) Z p :=
    (cylinderTangentialCoordinateDeriv_eq_sliceIteratedFDeriv hDr m j hp).symm.trans
      (cylinderTangentialCoordinateDeriv_dirDeriv hD hz (radialDir n) m j hp)
  constructor
  · have hNear : L ∘ fQ =ᶠ[𝓝 p.2] (fun y => p.1⁻¹ • fZ y) := by
      filter_upwards [isOpen_ball.mem_nhds hp.2] with y hy
      exact hLower (p.1, y) ⟨hp.1, hy⟩
    calc
      L (Qm p) = iteratedFDeriv ℝ m (L ∘ fQ) p.2 w := by
        rw [L.iteratedFDeriv_comp_left hQAt (by simp)]
        exact congrArg L hQjet
      _ = iteratedFDeriv ℝ m (fun y => p.1⁻¹ • fZ y) p.2 w := by
        rw [(hNear.iteratedFDeriv ℝ m).eq_of_nhds]
      _ = p.1⁻¹ • Z p := by
        rw [iteratedFDeriv_const_smul_apply' (hZAt.of_le (by simp)), hZjet]; rfl
  · have hNear : fH =ᶠ[𝓝 p.2] ((T ∘ fQ) + (G ∘ fR)) := by
      filter_upwards [isOpen_ball.mem_nhds hp.2] with y hy
      exact hHessian (p.1, y) ⟨hp.1, hy⟩
    have hTAt : ContDiffAt ℝ m (T ∘ fQ) p.2 :=
      (T.contDiff.contDiffAt.comp p.2 hQAt).of_le (by simp)
    have hGAt : ContDiffAt ℝ m (G ∘ fR) p.2 :=
      (G.contDiff.contDiffAt.comp p.2 hRAt).of_le (by simp)
    calc
      Hm p = iteratedFDeriv ℝ m fH p.2 w :=
        cylinderTangentialCoordinateDeriv_eq_sliceIteratedFDeriv hSmoothH m j hp
      _ = iteratedFDeriv ℝ m ((T ∘ fQ) + (G ∘ fR)) p.2 w := by
        rw [(hNear.iteratedFDeriv ℝ m).eq_of_nhds]
      _ = T (Qm p) + G (dirDeriv (radialDir n) Z p) := by
        rw [iteratedFDeriv_add_apply hTAt hGAt, T.iteratedFDeriv_comp_left hQAt (by simp),
          G.iteratedFDeriv_comp_left hRAt (by simp)]
        change T (iteratedFDeriv ℝ m fQ p.2 w) + G (iteratedFDeriv ℝ m fR p.2 w) = _
        rw [← hQjet, hRjet]

end Schauder.Analyticity
