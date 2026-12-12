import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Charts.LinkTangentFiber
import Schauder.Geometry.Link.Jets.LinkProjectedDerivative

/-! Pairing the projected normal Hessian with a normal vector. -/

namespace Schauder

open scoped ContDiff InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Pairing the normal Hessian with a normal vector splits into the ambient
covariant Hessian and the product of the transverse first derivatives.
The latter terms cancel in Green's identity after tracing by the metric. -/
theorem LinkAtlas.inner_linkChartJet_two_eq (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (I : Fin 2 → Fin l) (v : sphericalNormalFiber Γ (A.param i p)) :
    let x := A.param i
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    let f (q : Vec l) := (u.val (x q)).val
    let dir (a : Fin l) := EuclideanSpace.single a (1 : ℝ)
    ⟪linkChartJet x u.val 2 p I, v.val⟫_ℝ =
      ⟪chartPartial (I 0) (chartPartial (I 1) f) p -
        ∑ a : Fin l, linkChristoffel x p (I 0) (I 1) a • chartPartial a f p, v.val⟫_ℝ +
      ⟪fderiv ℝ P p (dir (I 1)) (f p), fderiv ℝ P p (dir (I 0)) v.val⟫_ℝ := by
  intro x P f dir
  have hP : DifferentiableAt ℝ P p :=
    (A.contDiffAt_sphericalNormalProjection hsphere hp 1).differentiableAt (by norm_num)
  have hf : ContDiffAt ℝ 2 f p :=
    (u.property i 2).contDiffAt (x.open_source.mem_nhds hp)
  have hSymm (q : Vec l) (a b : Vec d) : ⟪P q a, b⟫_ℝ = ⟪a, P q b⟫_ℝ :=
    (sphericalNormalFiber Γ (x q)).inner_starProjection_left_eq_right a b
  have hId (q : Vec l) (a : Vec d) : P q (P q a) = P q a :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hFix (q : Vec l) : P q (f q) = f q :=
    Submodule.starProjection_eq_self_iff.mpr (u.val (x q)).property
  have hv : P p v.val = v.val := Submodule.starProjection_eq_self_iff.mpr v.property
  have hPair (a : Vec d) : ⟪P p a, v.val⟫_ℝ = ⟪a, v.val⟫_ℝ := (hSymm p a v.val).trans (by rw [hv])
  have hDj : DifferentiableAt ℝ (chartPartial (I 1) f) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  have hsecond :
      chartPartial (I 0) (fun q => P q (chartPartial (I 1) f q)) p =
        P p (chartPartial (I 0) (chartPartial (I 1) f) p) +
          fderiv ℝ P p (dir (I 0)) (chartPartial (I 1) f p) := by
    exact congrArg (fun L : Vec l →L[ℝ] Vec d => L (dir (I 0))) (fderiv_clm_apply hP hDj)
  have hCross := inner_projection_fderiv_fderiv_eq hP (hf.differentiableAt (by norm_num))
    hSymm hId hFix (dir (I 0)) (dir (I 1)) hv
  change ⟪P p (fderiv ℝ P p (dir (I 0)) (chartPartial (I 1) f p)), v.val⟫_ℝ =
    ⟪fderiv ℝ P p (dir (I 1)) (f p), fderiv ℝ P p (dir (I 0)) v.val⟫_ℝ at hCross
  rw [linkChartJet_two_eq x u.val p I]
  change ⟪P p (chartPartial (I 0) (fun q => P q (chartPartial (I 1) f q)) p) -
      ∑ a : Fin l, linkChristoffel x p (I 0) (I 1) a • P p (chartPartial a f p), v.val⟫_ℝ = _
  rw [hsecond, map_add, hId, inner_sub_left, inner_add_left, hPair, hCross,
    inner_sub_left, sum_inner, sum_inner]
  simp only [real_inner_smul_left, hPair]
  abel

/-- The coordinate trace of the scalar covariant Hessian, applied to each
ambient component of a vector-valued map. -/
def LinkAtlas.ambientHessianTrace (A : LinkAtlas l Γ) (i : Fin A.count)
    (f : Vec l → Vec d) (p : Vec l) : Vec d :=
  let x := A.param i
  ∑ I : Fin 2 → Fin l, (linkChartMetric x p)⁻¹ (I 0) (I 1) •
    (chartPartial (I 0) (chartPartial (I 1) f) p -
      ∑ a : Fin l, linkChristoffel x p (I 0) (I 1) a • chartPartial a f p)

/-- The antisymmetric part of the Jacobi pairing agrees in each chart
with that of the ambient-component Hessian trace. -/
theorem LinkAtlas.linkJacobiAt_pairing_sub_eq_ambient (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u v : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let f (q : Vec l) := (u.val (A.param i q)).val
    let g (q : Vec l) := (v.val (A.param i q)).val
    ⟪linkJacobiAt A u i p, g p⟫_ℝ - ⟪f p, linkJacobiAt A v i p⟫_ℝ =
      ⟪A.ambientHessianTrace i f p, g p⟫_ℝ - ⟪f p, A.ambientHessianTrace i g p⟫_ℝ := by
  intro f g
  let x := A.param i
  let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
  let dir (a : Fin l) := EuclideanSpace.single a (1 : ℝ)
  let h := (linkChartMetric x (p : Vec l))⁻¹
  let correction (u v : Vec d) :=
    ∑ I : Fin 2 → Fin l, h (I 0) (I 1) *
      ⟪fderiv ℝ P p (dir (I 1)) u, fderiv ℝ P p (dir (I 0)) v⟫_ℝ
  have hPair (a b : SmoothNormalSection A) :
      ⟪linkNormalLaplacianAt A a i p, (b.val (x p)).val⟫_ℝ =
        ⟪A.ambientHessianTrace i (fun q => (a.val (x q)).val) p, (b.val (x p)).val⟫_ℝ +
          correction (a.val (x p)).val (b.val (x p)).val := by
    rw [A.linkNormalLaplacianAt_trace]
    simp only [sum_inner, real_inner_smul_left]
    have he (I : Fin 2 → Fin l) := A.inner_linkChartJet_two_eq hsphere a p.property I (b.val (x p))
    simp only [he, mul_add, Finset.sum_add_distrib, ambientHessianTrace, correction, h, x, P,
      dir, sum_inner, real_inner_smul_left]
  have hgSymm (a b : Fin l) : h a b = h b a := by
    dsimp only [h, x]
    rw [← A.sum_projectedChartCoeff_mul p.property a b, ← A.sum_projectedChartCoeff_mul p.property b a]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hSymm : correction (f p) (g p) = correction (g p) (f p) := by
    let e := (Equiv.swap (0 : Fin 2) 1).arrowCongr (Equiv.refl (Fin l))
    have he₀ (I : Fin 2 → Fin l) : e I 0 = I 1 := by simp [e]
    have he₁ (I : Fin 2 → Fin l) : e I 1 = I 0 := by simp [e]
    unfold correction
    apply Fintype.sum_equiv e
    intro I
    rw [he₀, he₁, hgSymm (I 0) (I 1), real_inner_comm]
  have hpot := A.inner_linkJacobiAt_potential_symm u v i p
  rw [inner_sub_left, inner_sub_right] at hpot
  have hUv := hPair u v
  change ⟪linkNormalLaplacianAt A u i p, g p⟫_ℝ =
    ⟪A.ambientHessianTrace i f p, g p⟫_ℝ + correction (f p) (g p) at hUv
  have hVu : ⟪f p, linkNormalLaplacianAt A v i p⟫_ℝ =
      ⟪f p, A.ambientHessianTrace i g p⟫_ℝ + correction (g p) (f p) := by
    calc
      _ = ⟪linkNormalLaplacianAt A v i p, f p⟫_ℝ := real_inner_comm _ _
      _ = ⟪A.ambientHessianTrace i g p, f p⟫_ℝ + correction (g p) (f p) := hPair v u
      _ = _ := congrArg (· + correction (g p) (f p)) (real_inner_comm _ _)
  change ⟪linkJacobiAt A u i p, g p⟫_ℝ - ⟪linkNormalLaplacianAt A u i p, g p⟫_ℝ =
    ⟪f p, linkJacobiAt A v i p⟫_ℝ - ⟪f p, linkNormalLaplacianAt A v i p⟫_ℝ at hpot
  have hsub {a b c d : ℝ} (he : a - b = c - d) : a - c = b - d := by linarith only [he]
  calc
    _ = ⟪linkNormalLaplacianAt A u i p, g p⟫_ℝ - ⟪f p, linkNormalLaplacianAt A v i p⟫_ℝ :=
      hsub hpot
    _ = _ := by rw [hUv, hVu, hSymm]; abel

end

end Schauder
