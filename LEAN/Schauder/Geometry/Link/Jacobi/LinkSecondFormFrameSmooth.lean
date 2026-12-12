import Schauder.Geometry.Link.Jacobi.LinkJacobi
import Schauder.Geometry.Link.Charts.LinkTangentFiber
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Schauder

open scoped BigOperators ContDiff InnerProductSpace

/-- The components of the inverse metric are smooth at every point of a
regular chart. -/
theorem LinkAtlas.contDiffAt_chartMetric_inv
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (m : ℕ) (b c : Fin l) :
    ContDiffAt ℝ m (fun q => (linkChartMetric (A.param i) q)⁻¹ b c) p := by
  classical
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  let f (q : Vec l) : Vec d := (x q).val
  have hf : ContDiffAt ℝ (m + 1 : ℕ) f p :=
    (A.smooth_param i (m + 1)).contDiffAt (x.open_source.mem_nhds hp)
  have hD : ContDiffAt ℝ m (fderiv ℝ f) p :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  have hvec (j : Fin l) : ContDiffAt ℝ m (linkChartVector x j) p := by
    change ContDiffAt ℝ m (fun q => fderiv ℝ f q (EuclideanSpace.single j 1)) p
    exact hD.clm_apply contDiffAt_const
  have hg (c e : Fin l) : ContDiffAt ℝ m (fun q => g q c e) p :=
    (hvec c).inner ℝ (hvec e)
  have hdet (M : Vec l → Matrix (Fin l) (Fin l) ℝ)
      (hM : ∀ c e, ContDiffAt ℝ m (fun q => M q c e) p) :
      ContDiffAt ℝ m (fun q => (M q).det) p := by
    let summand (q : Vec l) (σ : Equiv.Perm (Fin l)) : ℝ :=
      Equiv.Perm.sign σ • ∏ c : Fin l, M q (σ c) c
    have hsummand (σ : Equiv.Perm (Fin l)) :
        ContDiffAt ℝ m (fun q => summand q σ) p := by
      let factor (c : Fin l) (q : Vec l) : ℝ := M q (σ c) c
      have hterm : ContDiffAt ℝ m (fun q => ∏ c : Fin l, factor c q) p :=
        contDiffAt_prod (f := factor) (fun c _ => hM (σ c) c)
      have hsign : ContDiffAt ℝ m (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
        contDiffAt_const
      apply (hsign.mul hterm).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun q => by
        simp only [summand, factor, Units.smul_def, zsmul_eq_mul]
    simp only [Matrix.det_apply]
    change ContDiffAt ℝ m (fun q => ∑ σ : Equiv.Perm (Fin l), summand q σ) p
    exact ContDiffAt.sum (fun σ _ => hsummand σ)
  have hadj (c e : Fin l) : ContDiffAt ℝ m (fun q => (g q).adjugate c e) p := by
    simp only [Matrix.adjugate_apply]
    refine hdet _ ?_
    intro r s
    by_cases hr : r = e
    · let row : Fin l → ℝ := Pi.single c 1
      change ContDiffAt ℝ m (fun q => ((g q).updateRow e row) r s) p
      have hconst : ContDiffAt ℝ m (fun _ : Vec l => row s) p := contDiffAt_const
      simpa [Matrix.updateRow, Function.update, hr] using hconst
    · simpa [Matrix.updateRow, Function.update, hr, Ne.symm hr] using hg r s
  have hne : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric hp).det_pos
  have hrecip : ContDiffAt ℝ m (fun q => (g q).det⁻¹) p :=
    (hdet g hg).inv hne
  change ContDiffAt ℝ m (fun q => Ring.inverse (g q).det * (g q).adjugate b c) p
  simpa only [Ring.inverse_eq_inv'] using hrecip.mul (hadj b c)

private theorem contDiffAt_secondFormChartCoeff
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source)
    (m : ℕ) (hvec : ∀ c : Fin l, ContDiffAt ℝ m (linkChartVector (A.param i) c) p)
    (b : Fin l) (a : Fin d) :
    ContDiffAt ℝ m (fun q => projectedChartCoeff (A.param i) q b a) p := by
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  let E : Vec d := EuclideanSpace.single a 1
  change ContDiffAt ℝ m (fun q => ∑ c : Fin l,
    (g q)⁻¹ b c * ⟪linkChartVector x c q, E⟫_ℝ) p
  refine ContDiffAt.sum ?_
  intro c _
  exact (A.contDiffAt_chartMetric_inv hp m b c).mul ((hvec c).inner ℝ contDiffAt_const)

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The chart formula for the second form in the projected ambient frame. -/
def linkSecondFormFrameChart (A : LinkAtlas l Γ) (i : Fin A.count)
    (a b : Fin d) (q : Vec l) : Vec d :=
  let x := A.param i
  let P := (sphericalNormalFiber Γ (x q)).starProjection
  ∑ h : Fin l, ∑ j : Fin l,
    (projectedChartCoeff x q h a * projectedChartCoeff x q j b) •
      P (chartPartial h (linkChartVector x j) q)

theorem linkSecondFormFrameChart_eq (A : LinkAtlas l Γ) (i : Fin A.count)
    (a b : Fin d) (p : (A.param i).source) :
    linkSecondFormFrameChart A i a b p.val = linkSecondFormFrame A i p a b := rfl

/-- The second form in the projected ambient frame is smooth on the chart source. -/
theorem LinkAtlas.contDiffOn_linkSecondFormFrameChart (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (a b : Fin d) :
    ContDiffOn ℝ ∞ (linkSecondFormFrameChart A i a b) (A.param i).source := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  apply contDiffAt_infty.mpr
  intro m
  let x := A.param i
  let f (q : Vec l) : Vec d := (x q).val
  have hf : ContDiffAt ℝ (m + 1 + 1 : ℕ) f p :=
    (A.smooth_param i (m + 1 + 1)).contDiffAt (x.open_source.mem_nhds hp)
  have hD : ContDiffAt ℝ (m + 1 : ℕ) (fderiv ℝ f) p :=
    hf.fderiv_right (by exact_mod_cast le_rfl)
  have hvec (j : Fin l) : ContDiffAt ℝ (m + 1 : ℕ) (linkChartVector x j) p := by
    change ContDiffAt ℝ (m + 1 : ℕ)
      (fun q => fderiv ℝ f q (EuclideanSpace.single j 1)) p
    exact hD.clm_apply contDiffAt_const
  have hsecond (h j : Fin l) :
      ContDiffAt ℝ m (chartPartial h (linkChartVector x j)) p := by
    have hDj : ContDiffAt ℝ m (fderiv ℝ (linkChartVector x j)) p :=
      (hvec j).fderiv_right (by exact_mod_cast le_rfl)
    change ContDiffAt ℝ m
      (fun q => fderiv ℝ (linkChartVector x j) q (EuclideanSpace.single h 1)) p
    exact hDj.clm_apply contDiffAt_const
  have hproject : ContDiffAt ℝ m
      (fun q => (sphericalNormalFiber Γ (x q)).starProjection) p :=
    A.contDiffAt_sphericalNormalProjection hsphere hp m
  have hcoeff (h : Fin l) (c : Fin d) :
      ContDiffAt ℝ m (fun q => projectedChartCoeff x q h c) p :=
    contDiffAt_secondFormChartCoeff A i hp m
      (fun j => (hvec j).of_le (by exact_mod_cast Nat.le_succ m)) h c
  unfold linkSecondFormFrameChart
  refine ContDiffAt.sum fun h _ => ContDiffAt.sum fun j _ => ?_
  exact ((hcoeff h a).mul (hcoeff j b)).smul (hproject.clm_apply (hsecond h j))

/-- The second fundamental form term of the link Jacobi operator, acting on
the ambient vector space in chart coordinates. -/
def linkJacobiPotentialChart (A : LinkAtlas l Γ) (i : Fin A.count)
    (q : Vec l) : Vec d →L[ℝ] Vec d :=
  ∑ a : Fin d, ∑ b : Fin d,
    let B := linkSecondFormFrameChart A i a b q
    InnerProductSpace.rankOne ℝ B B

theorem linkJacobiPotentialChart_apply (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : (A.param i).source) (v : Vec d) :
    linkJacobiPotentialChart A i p.val v =
      ∑ a : Fin d, ∑ b : Fin d,
        ⟪linkSecondFormFrame A i p a b, v⟫_ℝ • linkSecondFormFrame A i p a b := by
  simp only [linkJacobiPotentialChart, sum_apply,
    InnerProductSpace.rankOne_apply, linkSecondFormFrameChart_eq]

private theorem contDiffOn_rankOne_self {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : X → E} {s : Set X} {n : ℕ∞ω} (h : ContDiffOn ℝ n f s) :
    ContDiffOn ℝ n (fun x => InnerProductSpace.rankOne ℝ (f x) (f x)) s := by
  let R : E →L[ℝ] E →L[ℝ] E →L[ℝ] E := InnerProductSpace.rankOne ℝ
  have hR := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := E) (F := E →L[ℝ] E →L[ℝ] E) (n := n) R
  exact (hR.comp_contDiffOn h).clm_apply h

/-- The zero-order Jacobi coefficient is smooth as an ambient endomorphism
on the chart source. -/
theorem LinkAtlas.contDiffOn_linkJacobiPotentialChart (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (linkJacobiPotentialChart A i) (A.param i).source := by
  unfold linkJacobiPotentialChart
  refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
  exact contDiffOn_rankOne_self (A.contDiffOn_linkSecondFormFrameChart hsphere i a b)

end

end Schauder
