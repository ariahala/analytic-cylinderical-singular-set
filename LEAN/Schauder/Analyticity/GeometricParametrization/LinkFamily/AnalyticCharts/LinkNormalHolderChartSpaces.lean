import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import TauCeti.Analysis.Holder.OpenSet

/-! # Normal section Hölder spaces over a finite chart cover -/

namespace Schauder.Analyticity

open Metric Set TauCeti TopologicalSpace
open scoped NNReal

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The open chart on which the height is measured before taking derivatives
on the smaller compact core. -/
def AnnularChartCover.heightChartOpens (C : AnnularChartCover A) (j : Fin C.count) :
    Opens (Vec l) := ⟨ball (C.center j) (2 * C.radius j), isOpen_ball⟩

/-- The compact chart core on which the output field is measured. -/
def AnnularChartCover.curvatureChartCore (C : AnnularChartCover A) (j : Fin C.count) :
    Set (Vec l) := closedBall (C.center j) (C.radius j)

abbrev LinkHolderChartHeights (C : AnnularChartCover A) (α : ℝ≥0) :=
  ∀ j, CkHolderSpaceOn 2 α (C.heightChartOpens j) (Vec d)

abbrev LinkHolderChartCurvatures (C : AnnularChartCover A) (α : ℝ≥0) :=
  ∀ j, HolderSpace α (C.curvatureChartCore j) (Vec d)

private def normalChartSubmodule {ι : Type*} {X : ι → Type*} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : ∀ j, X j → Γ) (eval : ∀ j, X j → V →L[ℝ] Vec d) : Submodule ℝ V where
  carrier := {u | (∀ j p, eval j p u ∈ sphericalNormalFiber Γ (x j p)) ∧
    ∀ i p j q, x i p = x j q → eval i p u = eval j q u}
  zero_mem' := by
    constructor
    · intro j p
      rw [map_zero]
      exact (sphericalNormalFiber Γ (x j p)).zero_mem
    · intro i p j q _
      rw [map_zero, map_zero]
  add_mem' := by
    rintro u v ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩
    constructor
    · intro j p
      rw [map_add]
      exact (sphericalNormalFiber Γ (x j p)).add_mem (hu₁ j p) (hv₁ j p)
    · intro i p j q h
      rw [map_add, map_add, hu₂ i p j q h, hv₂ i p j q h]
  smul_mem' := by
    rintro c u ⟨hu₁, hu₂⟩
    constructor
    · intro j p
      rw [map_smul]
      exact (sphericalNormalFiber Γ (x j p)).smul_mem c (hu₁ j p)
    · intro i p j q h
      rw [map_smul, map_smul, hu₂ i p j q h]

private theorem isClosed_normalChartSubmodule {ι : Type*} {X : ι → Type*} {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : ∀ j, X j → Γ) (eval : ∀ j, X j → V →L[ℝ] Vec d) :
    IsClosed (normalChartSubmodule x eval : Set V) := by
  have hNormal : IsClosed (⋂ j, ⋂ p : X j, {u : V | eval j p u ∈ sphericalNormalFiber Γ (x j p)}) :=
    isClosed_iInter fun j => isClosed_iInter fun p =>
      (sphericalNormalFiber Γ (x j p)).isClosed_of_finiteDimensional.preimage (eval j p).continuous
  have hOverlap : IsClosed (⋂ i, ⋂ p : X i, ⋂ j, ⋂ q : X j,
      ⋂ (_ : x i p = x j q), {u : V | eval i p u = eval j q u}) :=
    isClosed_iInter fun i => isClosed_iInter fun p => isClosed_iInter fun j =>
      isClosed_iInter fun q => isClosed_iInter fun _ => isClosed_eq (eval i p).continuous (eval j q).continuous
  convert hNormal.inter hOverlap using 1
  ext u
  change ((∀ j p, eval j p u ∈ sphericalNormalFiber Γ (x j p)) ∧
    ∀ i p j q, x i p = x j q → eval i p u = eval j q u) ↔ _
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq]

private theorem existsUnique_normalSection_of_mem_normalChartSubmodule
    {ι : Type*} {X : ι → Type*} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : ∀ j, X j → Γ) (eval : ∀ j, X j → V →L[ℝ] Vec d)
    (hcover : ∀ θ : Γ, ∃ (j : ι) (p : X j), x j p = θ)
    {u : V} (hu : u ∈ normalChartSubmodule x eval) :
    ∃! v : NormalSection Γ, ∀ j p, (v (x j p)).val = eval j p u := by
  classical
  obtain ⟨hNorm, hAgree⟩ := hu
  choose j p hp using hcover
  let v (θ : Γ) : sphericalNormalFiber Γ θ := ⟨eval (j θ) (p θ) u,
    (congrArg (fun η : Γ => eval (j θ) (p θ) u ∈ sphericalNormalFiber Γ η)
      (hp θ)).mp (hNorm (j θ) (p θ))⟩
  refine ⟨v, ?_, ?_⟩
  · intro i q
    exact hAgree (j (x i q)) (p (x i q)) i q (hp (x i q))
  · intro w hw
    funext θ
    apply Subtype.ext
    exact (congrArg (fun η => (w η).val) (hp θ).symm).trans (hw (j θ) (p θ))

private def heightEvalL {Ω : Opens (Vec l)} (p : Ω) :
    CkHolderSpaceOn 2 α Ω (Vec d) →L[ℝ] Vec d :=
  LinearMap.mkContinuous
    { toFun := fun u => u p
      map_add' := fun u v => congrFun (CkHolderSpaceOn.coe_add u v) p
      map_smul' := fun c u => congrFun (CkHolderSpaceOn.coe_smul c u) p }
    1 fun u => by
      change ‖u p‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using u.norm_apply_le p

private def heightProductEval (C : AnnularChartCover A) (j : Fin C.count)
    (p : C.heightChartOpens j) : LinkHolderChartHeights C α →L[ℝ] Vec d :=
  (heightEvalL (α := α) p).comp (ContinuousLinearMap.proj j)

set_option maxHeartbeats 650000 in
private theorem heightProductEval_apply (C : AnnularChartCover A) (j : Fin C.count)
    (p : C.heightChartOpens j) (V : LinkHolderChartHeights C α) :
    heightProductEval (α := α) C j p V = V j p := by
  simp only [heightProductEval, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    heightEvalL, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

private def curvatureProductEval (C : AnnularChartCover A) (j : Fin C.count)
    (p : C.curvatureChartCore j) : LinkHolderChartCurvatures C α →L[ℝ] Vec d :=
  (HolderSpace.evalCLM p).comp (ContinuousLinearMap.proj j)

/-- The chart tuples that represent a single `C^{2,α}` normal height. The
norm on this submodule is the maximum of the chart height norms. -/
def linkNormalHolderHeightSpace (C : AnnularChartCover A) (α : ℝ≥0) :
    Submodule ℝ (LinkHolderChartHeights C α) :=
  normalChartSubmodule (fun j (p : C.heightChartOpens j) => A.param (C.index j) p)
    (heightProductEval (α := α) C)

/-- The `C^{0,α}` normal sections represented by compatible Hölder fields
on the compact chart cores, with the maximum of their chart norms. -/
def linkNormalHolderCurvatureSpace (C : AnnularChartCover A) (α : ℝ≥0) :
    Submodule ℝ (LinkHolderChartCurvatures C α) :=
  normalChartSubmodule (fun j (p : C.curvatureChartCore j) => A.param (C.index j) p)
    (curvatureProductEval (α := α) C)

theorem isClosed_linkNormalHolderHeightSpace (C : AnnularChartCover A) (α : ℝ≥0) :
    IsClosed (linkNormalHolderHeightSpace C α : Set (LinkHolderChartHeights C α)) :=
  isClosed_normalChartSubmodule _ _

theorem isClosed_linkNormalHolderCurvatureSpace (C : AnnularChartCover A) (α : ℝ≥0) :
    IsClosed (linkNormalHolderCurvatureSpace C α : Set (LinkHolderChartCurvatures C α)) :=
  isClosed_normalChartSubmodule _ _

set_option maxHeartbeats 650000 in
/-- A compatible tuple of chart heights determines a unique normal section
on the link. -/
theorem linkNormalHolderHeightSpace_existsUnique_section (C : AnnularChartCover A)
    (V : linkNormalHolderHeightSpace C α) :
    ∃! v : NormalSection Γ, ∀ (j) (p : C.heightChartOpens j),
      (v (A.param (C.index j) p)).val = V.val j p := by
  have hcover (θ : Γ) : ∃ (j : Fin C.count) (p : C.heightChartOpens j),
      A.param (C.index j) p = θ := by
    obtain ⟨j, p, hp, heq⟩ := C.covers θ
    have hp' : p ∈ (C.heightChartOpens j : Set (Vec l)) := by
      change p ∈ ball (C.center j) (2 * C.radius j)
      exact ball_subset_ball (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) hp
    exact ⟨j, ⟨p, hp'⟩, heq⟩
  simpa only [heightProductEval_apply] using
    (existsUnique_normalSection_of_mem_normalChartSubmodule
      (fun j (p : C.heightChartOpens j) => A.param (C.index j) p)
      (heightProductEval (α := α) C) hcover (u := V.val) V.property)

/-- A compatible tuple of Hölder curvature fields on the cores determines
a unique normal section on the whole link. -/
theorem linkNormalHolderCurvatureSpace_existsUnique_section (C : AnnularChartCover A)
    (U : linkNormalHolderCurvatureSpace C α) :
    ∃! u : NormalSection Γ, ∀ (j) (p : C.curvatureChartCore j),
      (u (A.param (C.index j) p)).val = U.val j p := by
  have hcover (θ : Γ) : ∃ (j : Fin C.count) (p : C.curvatureChartCore j),
      A.param (C.index j) p = θ := by
    obtain ⟨j, p, hp, heq⟩ := C.covers θ
    exact ⟨j, ⟨p, ball_subset_closedBall hp⟩, heq⟩
  simpa only [curvatureProductEval, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, HolderSpace.evalCLM_apply] using
    (existsUnique_normalSection_of_mem_normalChartSubmodule _ _ hcover U.property)

theorem mem_linkNormalHolderCurvatureSpace (C : AnnularChartCover A)
    (U : LinkHolderChartCurvatures C α) : U ∈ linkNormalHolderCurvatureSpace C α ↔
      (∀ j (p : C.curvatureChartCore j), U j p ∈ sphericalNormalFiber Γ (A.param (C.index j) p)) ∧
      ∀ i (p : C.curvatureChartCore i) j (q : C.curvatureChartCore j),
        A.param (C.index i) p = A.param (C.index j) q → U i p = U j q := by
  change ((∀ j (p : C.curvatureChartCore j),
      curvatureProductEval C j p U ∈ sphericalNormalFiber Γ (A.param (C.index j) p)) ∧
    ∀ i (p : C.curvatureChartCore i) j (q : C.curvatureChartCore j),
      A.param (C.index i) p = A.param (C.index j) q →
      curvatureProductEval C i p U = curvatureProductEval C j q U) ↔ _
  simp only [curvatureProductEval, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, HolderSpace.evalCLM_apply]

end

end Schauder.Analyticity
