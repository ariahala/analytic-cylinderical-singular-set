import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingModelBounds

/-! # Angular and parameter estimates for the reconstruction fields -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {C : AnnularChartCover A}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {r K : ℝ}

private theorem AnnularChartCover.exists_closedCore_preimage (C : AnnularChartCover A) (θ : Γ) :
    ∃ (i : Fin C.count) (x : Vec l), x ∈ closedBall (C.center i) (2*C.radius i) ∧
      A.param (C.index i) x = θ := by
  obtain ⟨i,x,hx,he⟩ := C.covers θ
  exact ⟨i,x,(closedBall_subset_closedBall (by linarith only [(C.good i).1] :
    C.radius i ≤ 2*C.radius i)) (ball_subset_closedBall hx),he⟩

/-- The direction error is linear in the size of the degree-one parameter
uniformly on the whole link. -/
theorem SimonSliceEmbeddingModelBounds.direction_error_le (h : SimonSliceEmbeddingModelBounds C v r K)
    {b : ↥(linkDegreeOneSubspace A k)} (hb : b ∈ closedBall 0 r) (θ : Γ) :
    ‖linkDirection (v b) θ - θ.val‖ ≤ K*‖b‖ := by
  obtain ⟨i,x,hx,rfl⟩ := C.exists_closedCore_preimage θ
  exact (h.direction i).value b hb x hx

/-- The parameter derivative of the direction is bounded uniformly on the
whole link. -/
theorem SimonSliceEmbeddingModelBounds.direction_parameter_derivative_le
    (h : SimonSliceEmbeddingModelBounds C v r K) {b : ↥(linkDegreeOneSubspace A k)}
    (hb : b ∈ closedBall 0 r) (θ : Γ) :
    ‖fderiv ℝ (fun a => linkDirection (v a) θ) b‖ ≤ K := by
  obtain ⟨i,x,hx,rfl⟩ := C.exists_closedCore_preimage θ
  simpa only [sliceEmbeddingDirectionError,fderiv_sub_const] using (h.direction i).parameter b hb x hx

/-- Uniform error of the ambient transport from the identity. -/
theorem SimonSliceEmbeddingModelBounds.transport_error_le (h : SimonSliceEmbeddingModelBounds C v r K)
    {b : ↥(linkDegreeOneSubspace A k)} (hb : b ∈ closedBall 0 r) (θ : Γ) :
    ‖linkPolarNormalTransportAt (v b) θ - 1‖ ≤ K*‖b‖ := by
  obtain ⟨i,x,hx,rfl⟩ := C.exists_closedCore_preimage θ
  exact (h.transport i).value b hb x hx

/-- Uniform operator-norm bound for the actual transport, including its
action on vectors in the ambient transverse Euclidean space. -/
theorem SimonSliceEmbeddingModelBounds.transport_norm_le (h : SimonSliceEmbeddingModelBounds C v r K)
    {b : ↥(linkDegreeOneSubspace A k)} (hb : b ∈ closedBall 0 r) (θ : Γ) :
    ‖linkPolarNormalTransportAt (v b) θ‖ ≤ 1+K*‖b‖ := by
  let T := linkPolarNormalTransportAt (v b) θ
  have hOne : ‖(1 : Vec d →L[ℝ] Vec d)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  calc
    ‖T‖ = ‖(T-1)+1‖ := by rw [sub_add_cancel]
    _ ≤ ‖T-1‖ + ‖(1 : Vec d →L[ℝ] Vec d)‖ := norm_add_le _ _
    _ ≤ K*‖b‖+1 := add_le_add (h.transport_error_le hb θ) hOne
    _ = _ := add_comm ..

/-- Operator norm of the parameter derivative of the actual ambient
transport. -/
theorem SimonSliceEmbeddingModelBounds.transport_parameter_derivative_le
    (h : SimonSliceEmbeddingModelBounds C v r K) {b : ↥(linkDegreeOneSubspace A k)}
    (hb : b ∈ closedBall 0 r) (θ : Γ) :
    ‖fderiv ℝ (fun a => linkPolarNormalTransportAt (v a) θ) b‖ ≤ K := by
  obtain ⟨i,x,hx,rfl⟩ := C.exists_closedCore_preimage θ
  simpa only [sliceEmbeddingTransportError,fderiv_sub_const] using (h.transport i).parameter b hb x hx

/-- Uniform angular first-derivative estimate of the actual polar transport
on the doubled core of any chart. -/
theorem SimonSliceEmbeddingModelBounds.transport_angular_derivative_le
    (h : SimonSliceEmbeddingModelBounds C v r K) {b : ↥(linkDegreeOneSubspace A k)}
    (hb : b ∈ closedBall 0 r) (i : Fin C.count) {x : Vec l}
    (hx : x ∈ closedBall (C.center i) (2*C.radius i)) :
    ‖fderiv ℝ (fun z => linkPolarNormalTransportAt (v b) (A.param (C.index i) z)) x‖ ≤ K*‖b‖ := by
  have ht := (h.transport i).angular b hb x hx
  change ‖fderiv ℝ (fun z => linkPolarNormalTransportAt (v b) (A.param (C.index i) z) - 1) x‖ ≤ _ at ht
  simpa only [fderiv_sub_const] using ht

/-- The direction error at two parameters and angular coordinates in the
same chart. -/
theorem SimonSliceEmbeddingModelBounds.direction_error_difference_le
    (h : SimonSliceEmbeddingModelBounds C v r K) {b b' : ↥(linkDegreeOneSubspace A k)}
    (hb : b ∈ closedBall 0 r) (hb' : b' ∈ closedBall 0 r) (i : Fin C.count) {x x' : Vec l}
    (hx : x ∈ closedBall (C.center i) (2*C.radius i)) (hx' : x' ∈ closedBall (C.center i) (2*C.radius i)) :
    let θ := A.param (C.index i) x
    let θ' := A.param (C.index i) x'
    ‖(linkDirection (v b) θ - θ.val) - (linkDirection (v b') θ' - θ'.val)‖ ≤
      K*(‖b-b'‖+‖b‖*‖x-x'‖) :=
  (h.direction i).norm_sub_le (convex_closedBall ..) hb hb' hx hx'

/-- The variation of the actual transport at two points of a doubled
angular chart. -/
theorem SimonSliceEmbeddingModelBounds.transport_difference_le
    (h : SimonSliceEmbeddingModelBounds C v r K) {b b' : ↥(linkDegreeOneSubspace A k)}
    (hb : b ∈ closedBall 0 r) (hb' : b' ∈ closedBall 0 r) (i : Fin C.count) {x x' : Vec l}
    (hx : x ∈ closedBall (C.center i) (2*C.radius i)) (hx' : x' ∈ closedBall (C.center i) (2*C.radius i)) :
    ‖linkPolarNormalTransportAt (v b) (A.param (C.index i) x) -
      linkPolarNormalTransportAt (v b') (A.param (C.index i) x')‖ ≤ K*(‖b-b'‖+‖b‖*‖x-x'‖) := by
  simpa only [sliceEmbeddingTransportError,sub_sub_sub_cancel_right] using
    (h.transport i).norm_sub_le (convex_closedBall ..) hb hb' hx hx'

end Schauder.Analyticity
