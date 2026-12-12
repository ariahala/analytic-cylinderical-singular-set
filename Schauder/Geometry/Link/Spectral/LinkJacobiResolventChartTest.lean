import Schauder.Geometry.Link.Jacobi.LinkJacobiChartCoefficients

/-! Normal tests obtained from compactly supported ambient chart tests. -/

namespace Schauder

open Set Filter
open scoped ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem LinkAtlas.exists_smoothNormalSection_chart_test (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (φ : Vec l → Vec d) (hφ : ContDiff ℝ ∞ φ) (hcompact : HasCompactSupport φ)
    (hsource : tsupport φ ⊆ (A.param i).source) :
    ∃ W : SmoothNormalSection A,
      (∀ p ∈ (A.param i).source, (W.val (A.param i p)).val =
        (sphericalNormalFiber Γ (A.param i p)).starProjection (φ p)) ∧
      ∀ θ ∉ (A.param i) '' tsupport φ, (W.val θ).val = 0 := by
  classical
  let e := A.param i
  let K := e '' tsupport φ
  let w : NormalSection Γ := fun θ =>
    if θ ∈ e.target then (sphericalNormalFiber Γ θ).orthogonalProjectionOnto (φ (e.symm θ))
    else 0
  have hw (p : Vec l) (hp : p ∈ e.source) :
      (w (e p)).val = (sphericalNormalFiber Γ (e p)).starProjection (φ p) := by
    simp only [w, ite_eq_left (e.map_source hp), e.left_inv hp]
    rfl
  have hzero (θ : Γ) (hθ : θ ∉ K) : (w θ).val = 0 := by
    by_cases ht : θ ∈ e.target
    · have he : e.symm θ ∉ tsupport φ := fun h => hθ ⟨_, h, e.right_inv ht⟩
      have hz : φ (e.symm θ) = 0 := image_eq_zero_of_notMem_tsupport he
      simp [w, ht, hz]
    · simp [w, ht]
  have hK : IsClosed K :=
    (hcompact.image_of_continuousOn (e.continuousOn.mono hsource)).isClosed
  refine ⟨⟨w, ?_⟩, hw, hzero⟩
  intro j m q hq
  let x := A.param j
  have hqn := x.open_source.mem_nhds hq
  by_cases ht : x q ∈ e.target
  · let P (p : Vec l) := (sphericalNormalFiber Γ (x p)).starProjection
    have hP : ContDiffAt ℝ m P q := A.contDiffAt_sphericalNormalProjection hsphere hq m
    have htr : ContDiffAt ℝ m (fun p => e.symm (x p)) q := A.contDiffAt_transition hq ht m
    have hφ' : ContDiffAt ℝ m (fun p => φ (e.symm (x p))) q :=
      (hφ.of_le (by simp)).contDiffAt.comp q htr
    refine ((hP.clm_apply hφ').congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [x.continuousAt hq (e.open_target.mem_nhds ht)] with p hp
    change x p ∈ e.target at hp
    change (w (x p)).val = P p (φ (e.symm (x p)))
    simp only [w, ite_eq_left hp, P]
    rfl
  · have hqK : x q ∉ K := fun ⟨p, hp, heq⟩ => ht (heq ▸ e.map_source (hsource hp))
    refine ((contDiffAt_const (c := (0 : Vec d))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [x.continuousAt hq (hK.isOpen_compl.mem_nhds hqK)] with p hp
    exact hzero (x p) hp

end Schauder
