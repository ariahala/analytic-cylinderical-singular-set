import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetric
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazziTrace

/-! # Tracing angular tensor values in the projected ambient frame -/

namespace Schauder.Analyticity

open MeasureTheory
open scoped BigOperators ContDiff InnerProductSpace Matrix

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

/-- The components of a normal-valued tensor can be read in the projected
ambient frame.  The coordinate formula holds for any finite tensor rank. -/
theorem linkTensorValue_projectedFrame {b : ℕ} (T : NormalTensorSection Γ b)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin b → Fin d) :
    ((T (A.param i p) (fun j => projectedTangentCoord (A.param i p) (a j))).val) =
      ∑ I : Fin b → Fin l, (∏ j, projectedChartCoeff (A.param i) p (I j) (a j)) •
        linkTensorChartValue (A.param i) T p I := by
  classical
  let x := A.param i
  let θ := x p
  let t (c : Fin l) : linkTangentFiber Γ θ := ⟨linkChartVector x c p,A.linkChartVector_mem_tangent hp c⟩
  have he (j : Fin b) : projectedTangentCoord θ (a j) =
      ∑ c : Fin l, projectedChartCoeff x p c (a j) • t c := by
    apply Subtype.ext
    simpa only [Submodule.coe_sum, Submodule.coe_smul, t,projectedTangentCoord,
      Submodule.coe_orthogonalProjectionOnto_apply,θ,x] using
      (A.sum_projectedChartCoeff_smul_chartVector_eq_starProjection hp (a j)).symm
  have hc (I : Fin b → Fin l) : (T θ (fun j => t (I j))).val = linkTensorChartValue x T p I := by
    unfold linkTensorChartValue
    congr 2
    funext j
    exact ((linkTangentFiber Γ θ).orthogonalProjectionOnto_mem_subspace_eq_self (t (I j))).symm
  let F := (T θ).toMultilinearMap
  change (F (fun j => projectedTangentCoord θ (a j))).val = _
  simp only [he, MultilinearMap.map_sum, MultilinearMap.map_smul_univ, RingHom.id_apply,
    Submodule.coe_sum, Submodule.coe_smul]
  exact Finset.sum_congr rfl fun I _ => congrArg (_ • ·) (hc I)

/-- Metric contraction of the two covariant slots in the global projected frame. -/
def traceLinkTensor (T : NormalTensorSection Γ 2) : NormalSection Γ :=
  fun θ => ∑ a : Fin d, T θ (fun _ => projectedTangentCoord θ a)

/-- On a chart the projected-frame trace is contraction with the inverse metric. -/
theorem traceLinkTensor_eq_chart (T : NormalTensorSection Γ 2)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    (traceLinkTensor T (A.param i p)).val =
      ∑ I : Fin 2 → Fin l, (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1) •
        linkTensorChartValue (A.param i) T p I := by
  simp only [traceLinkTensor,Submodule.coe_sum,linkTensorValue_projectedFrame A T hp,Fin.prod_univ_two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_smul,A.sum_projectedChartCoeff_mul hp]

/-- The metric trace is a smooth normal section when the tensor is smooth in charts. -/
def smoothTraceLinkTensor (T : NormalTensorSection Γ 2)
    (hT : ∀ (i : Fin A.count) (a : ℕ) (I : Fin 2 → Fin l),
      ContDiffOn ℝ a (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source) :
    SmoothNormalSection A := by
  refine ⟨traceLinkTensor T, fun i a => ?_⟩
  apply ContDiffOn.congr _ (fun p hp => traceLinkTensor_eq_chart A T hp)
  apply ContDiffOn.sum
  intro I _
  have hg : ContDiffOn ℝ a (fun p => (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1))
      (A.param i).source := fun p hp => (A.contDiffAt_chartMetric_inv hp a (I 0) (I 1)).contDiffWithinAt
  exact hg.smul (hT i a I)

/-- All the covariant derivatives of a smooth normal-valued tensor remain
normal in their value slot. -/
theorem linkTensorChartJet_mem_normal {b : ℕ} (x : Vec l → Γ)
    (T : NormalTensorSection Γ b) (p : Vec l) (j : ℕ) (I : Fin (b+j) → Fin l) :
    linkTensorChartJet x T j p I ∈ sphericalNormalFiber Γ (x p) := by
  induction j with
  | zero => exact (T _ _).property
  | succ j ih =>
    rw [linkTensorChartJet]
    exact Submodule.sub_mem _ (Submodule.coe_mem _) <|
      Submodule.sum_mem _ fun _ _ => Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (ih _)

/-- Every covariant tensor jet is smooth on its chart. -/
theorem contDiffOn_linkTensorChartJet {b : ℕ} (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (T : NormalTensorSection Γ b) (i : Fin A.count)
    (hT : ∀ (a : ℕ) (I : Fin b → Fin l),
      ContDiffOn ℝ a (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (j : ℕ) (I : Fin (b+j) → Fin l) (a : ℕ) :
    ContDiffOn ℝ a (fun p => linkTensorChartJet (A.param i) T j p I) (A.param i).source := by
  induction j generalizing a with
  | zero => exact hT a I
  | succ j ih =>
    intro p hp
    apply ContDiffAt.contDiffWithinAt
    let x := A.param i
    let J : Fin (b+j) → Fin l := fun t => I t.succ
    let W (K : Fin (b+j) → Fin l) (q : Vec l) := linkTensorChartJet x T j q K
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    have hnear := x.open_source.mem_nhds hp
    have hw (K : Fin (b+j) → Fin l) (m : ℕ) : ContDiffAt ℝ m (W K) p :=
      (ih K m).contDiffAt hnear
    have hD : ContDiffAt ℝ a (fderiv ℝ (W J)) p :=
      (hw J (a+1)).fderiv_right (by exact_mod_cast le_rfl)
    have hpartial : ContDiffAt ℝ a (chartPartial (I 0) (W J)) p := hD.clm_apply contDiffAt_const
    have hP : ContDiffAt ℝ a P p := A.contDiffAt_sphericalNormalProjection hs hp a
    change ContDiffAt ℝ a (fun q => P q (chartPartial (I 0) (W J) q) -
      ∑ t : Fin (b+j), ∑ c : Fin l, linkChristoffel x q (I 0) (J t) c • W (Function.update J t c) q) p
    apply (hP.clm_apply hpartial).sub
    apply ContDiffAt.sum
    intro _ _
    apply ContDiffAt.sum
    intro _ _
    exact ((A.contDiffOn_linkChristoffel i _ _ _ a).contDiffAt hnear).smul (hw _ a)

end
end Schauder.Analyticity
