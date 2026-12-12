import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelSliceAreaAcceleration
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonAngularChartTransition

/-! # Chart independence of the relative Gram density for a varied cylinder -/

namespace Schauder.Analyticity
open Matrix Set Filter
open scoped Topology InnerProductSpace
noncomputable section

private theorem sqrt_gram_change {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (F G : ι → E) (M : Matrix ι ι ℝ)
    (h : ∀ a, F a = ∑ b, M a b • G b) :
    Real.sqrt (gram ℝ F).det = |M.det| * Real.sqrt (gram ℝ G).det := by
  have eq : gram ℝ F = M * gram ℝ G * M.transpose := by
    ext i j
    rw [gram_apply, h, h]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      Matrix.mul_apply, gram_apply, transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [eq, det_mul, det_mul, det_transpose,
    show M.det * (gram ℝ G).det * M.det = M.det ^ 2 * (gram ℝ G).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

private theorem sqrt_gram_angularChange {m l d : ℕ}
    (B : Fin m → Vec d) (L : Vec l →L[ℝ] Vec d) (T : Vec l →L[ℝ] Vec l) :
    let e := EuclideanSpace.basisFun (Fin l) ℝ
    let C : Matrix (Fin l) (Fin l) ℝ := fun a b => e.repr (T (e a)) b
    Real.sqrt (gram ℝ (Sum.elim B (fun a => L (T (e a))))).det =
      |C.det| * Real.sqrt (gram ℝ (Sum.elim B (fun a => L (e a)))).det := by
  intro e C
  let M : Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ := fromBlocks 1 0 0 C
  have hm : M.det = C.det := by simp [M]
  rw [← hm]
  apply sqrt_gram_change
  intro j
  cases j with
  | inl j => simp [M,Fintype.sum_sum_type,Matrix.one_apply,ite_smul,Finset.sum_ite_eq]
  | inr j =>
    simp only [M,Fintype.sum_sum_type,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.zero_apply,zero_smul,Finset.sum_const_zero,zero_add,Sum.elim_inl,Sum.elim_inr]
    have he := (e.sum_repr (T (e j)))
    simpa only [map_sum,map_smul,C] using (congrArg L he).symm

private theorem angularDerivative_transition {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (f : Γ → Vec d) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hf : DifferentiableAt ℝ (fun z => f (A.param j z)) y) :
    fderiv ℝ (fun z => f (A.param i z)) x = (fderiv ℝ (fun z => f (A.param j z)) y).comp
      (fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x) := by
  let T := fun z => (A.param j).symm (A.param i z)
  have ht : A.param i x ∈ (A.param j).target := he ▸ (A.param j).map_source hy
  have hxy : T x = y := by dsimp [T]; rw [he,(A.param j).left_inv hy]
  have hh : DifferentiableAt ℝ T x := (A.contDiffAt_transition hx ht 1).differentiableAt (by decide)
  have hf' : DifferentiableAt ℝ (fun z => f (A.param j z)) (T x) := hxy ▸ hf
  have hn : ∀ᶠ z in 𝓝 x, A.param i z ∈ (A.param j).target :=
    (A.param i).continuousAt hx ((A.param j).open_target.mem_nhds ht)
  have heq : (fun z => f (A.param i z)) =ᶠ[𝓝 x] (fun z => f (A.param j z)) ∘ T :=
    hn.mono fun z hz => congrArg f ((A.param j).right_inv hz).symm
  simpa only [hxy] using ((hf'.hasFDerivAt.comp x hh.hasFDerivAt).congr_of_eventuallyEq heq).fderiv

open private det_modelSplitFrame from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelSliceAreaAcceleration

/-- Relative area is unchanged by a change of angular coordinates at every time
at which the displacement is differentiable in the link variable. -/
theorem simonModelDisplacedAreaDensity_eq_of_overlap {l d n : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (D : ℝ → Point n → Γ → Vec d) (p : Point n) (t : ℝ) {i j : Fin A.count} {x y : Vec l}
    (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source) (he : A.param i x = A.param j y)
    (hD : DifferentiableAt ℝ (fun z => D t p (A.param j z)) y) :
    simonModelDisplacedAreaDensity A D p i x t = simonModelDisplacedAreaDensity A D p j y t := by
  let S := (splitCoords d n).symm.toContinuousLinearMap
  let E := S.comp (ContinuousLinearMap.inl ℝ (Vec d) (Vec n))
  let T := fderiv ℝ (fun z => (A.param j).symm (A.param i z)) x
  let e := EuclideanSpace.basisFun (Fin l) ℝ
  let C : Matrix (Fin l) (Fin l) ℝ := fun a b => e.repr (T (e a)) b
  let F (i : Fin A.count) (x : Vec l) := simonModelBaseAngularFrame (n := n) A i x
  let G (i : Fin A.count) (x : Vec l) (u) := F i x u + simonHorizontalAccelerationFrame A (D t) p i x u
  let P := fderiv ℝ (fun z => (A.param j z).val) y
  let Q := fderiv ℝ (fun z => D t p (A.param j z)) y
  have hP := angularDerivative_transition A Subtype.val hx hy he
    (((A.smooth_param j 1).contDiffAt ((A.param j).open_source.mem_nhds hy)).differentiableAt (by decide))
  have hQ := angularDerivative_transition A (D t p) hx hy he hD
  have heval (u : Fin l) : e u = EuclideanSpace.single u 1 := EuclideanSpace.basisFun_apply _ _ _
  let Fbase (z : Fin (n+1)) := F j y (.inl z)
  let Gbase (z : Fin (n+1)) := G j y (.inl z)
  let L := E.comp (P + p.1⁻¹ • Q)
  have Fi : F i x = Sum.elim Fbase (fun a => E (P (T (e a)))) := by
    funext u
    cases u with
    | inl u => simp only [F,Fbase,simonModelBaseAngularFrame,simonModelSplitFrame,Sum.elim_inl,he]
    | inr u =>
      change E (fderiv ℝ (fun z => (A.param i z).val) x _) = _
      simp only [Sum.elim_inr,heval,hP]
      rfl
  have Fj : F j y = Sum.elim Fbase (fun a => E (P (e a))) := by
    funext u; cases u with
    | inl u => rfl
    | inr u => simp only [Sum.elim_inr,heval]; rfl
  have Gi : G i x = Sum.elim Gbase (fun a => L (T (e a))) := by
    funext u
    cases u with
    | inl u => simp only [G,Gbase,F,simonModelBaseAngularFrame,simonModelSplitFrame,
        simonHorizontalAccelerationFrame,Sum.elim_inl,he]
    | inr u =>
      change E (fderiv ℝ (fun z => (A.param i z).val) x _) +
        E (p.1⁻¹ • fderiv ℝ (fun z => D t p (A.param i z)) x _) =
        E (P (T (e u)) + p.1⁻¹ • Q (T (e u)))
      rw [hP,hQ,map_add,heval]
      rfl
  have Gj : G j y = Sum.elim Gbase (fun a => L (e a)) := by
    funext u
    cases u with
    | inl u => rfl
    | inr u =>
      simp only [Sum.elim_inr,heval]
      exact (E.map_add (P (EuclideanSpace.single u 1)) (p.1⁻¹ • Q (EuclideanSpace.single u 1))).symm
  have ref : Real.sqrt (gram ℝ (F i x)).det = |C.det| * Real.sqrt (gram ℝ (F j y)).det := by
    rw [Fi,Fj]
    exact sqrt_gram_angularChange Fbase (E.comp P) T
  have dis : Real.sqrt (gram ℝ (G i x)).det = |C.det| * Real.sqrt (gram ℝ (G j y)).det := by
    rw [Gi,Gj]
    exact sqrt_gram_angularChange Gbase L T
  rw [det_modelSplitFrame (A := A) hs n i hx,det_modelSplitFrame (A := A) hs n j hy] at ref
  have pos := Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos
  have nz : |C.det| ≠ 0 := by intro hz; rw [hz,zero_mul] at ref; exact pos.ne' ref
  change Real.sqrt (gram ℝ (G i x)).det / _ = Real.sqrt (gram ℝ (G j y)).det / _
  rw [dis,ref,mul_div_mul_left _ _ nz]

end
end Schauder.Analyticity
