import Schauder.Geometry.Link.Jacobi.LinkJacobi
import Schauder.Geometry.Link.Charts.LinkTangentFiber
import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetDescent

namespace Schauder

open scoped BigOperators InnerProductSpace

private theorem continuousAt_finset_sum_secondForm
    {X ι Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {p : X}
    (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ j ∈ s, ContinuousAt (f j) p) :
    ContinuousAt (fun q => ∑ j ∈ s, f j q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem continuousAt_finset_prod_secondForm
    {X ι : Type*} [TopologicalSpace X] {p : X}
    (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ j ∈ s, ContinuousAt (f j) p) :
    ContinuousAt (fun q => ∏ j ∈ s, f j q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousAt_const
  | insert j s hj ih =>
    simp only [Finset.prod_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).mul
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem continuousAt_secondFormChartCoeff
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source)
    (hvec : ∀ c : Fin l, ContinuousAt (linkChartVector (A.param i) c) p)
    (b : Fin l) (a : Fin d) :
    ContinuousAt (fun q => projectedChartCoeff (A.param i) q b a) p := by
  classical
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hg (c e : Fin l) : ContinuousAt (fun q => g q c e) p :=
    (hvec c).inner (hvec e)
  have hdet (M : Vec l → Matrix (Fin l) (Fin l) ℝ)
      (hM : ∀ c e, ContinuousAt (fun q => M q c e) p) :
      ContinuousAt (fun q => (M q).det) p := by
    let summand (q : Vec l) (σ : Equiv.Perm (Fin l)) : ℝ :=
      Equiv.Perm.sign σ • ∏ c : Fin l, M q (σ c) c
    have hsummand (σ : Equiv.Perm (Fin l)) :
        ContinuousAt (fun q => summand q σ) p := by
      let factor (c : Fin l) (q : Vec l) : ℝ := M q (σ c) c
      have hterm : ContinuousAt (fun q => ∏ c : Fin l, factor c q) p :=
        continuousAt_finset_prod_secondForm Finset.univ factor (fun c _ => hM (σ c) c)
      have hsign : ContinuousAt (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
        continuousAt_const
      apply (hsign.mul hterm).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun q => by
        simp only [summand, factor, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
    simp only [Matrix.det_apply]
    change ContinuousAt (fun q => ∑ σ : Equiv.Perm (Fin l), summand q σ) p
    exact continuousAt_finset_sum_secondForm Finset.univ (fun σ q => summand q σ)
      (fun σ _ => hsummand σ)
  have hadj (c e : Fin l) : ContinuousAt (fun q => (g q).adjugate c e) p := by
    simp only [Matrix.adjugate_apply]
    refine hdet _ ?_
    intro r s
    by_cases hr : r = e
    · let row : Fin l → ℝ := Pi.single c 1
      change ContinuousAt (fun q => ((g q).updateRow e row) r s) p
      have hconst : ContinuousAt (fun _ : Vec l => row s) p := continuousAt_const
      simpa [Matrix.updateRow, Function.update, hr] using hconst
    · simpa [Matrix.updateRow, Function.update, hr, Ne.symm hr] using hg r s
  have hne : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric hp).det_pos
  have hrecip : ContinuousAt (fun q => (g q).det⁻¹) p :=
    (hdet g hg).inv₀ hne
  have hinv (c : Fin l) : ContinuousAt (fun q => (g q)⁻¹ b c) p := by
    change ContinuousAt (fun q => Ring.inverse (g q).det * (g q).adjugate b c) p
    have h : ContinuousAt (fun q => (g q).det⁻¹ * (g q).adjugate b c) p :=
      hrecip.mul (hadj b c)
    simpa only [Ring.inverse_eq_inv'] using h
  let E : Vec d := EuclideanSpace.single a 1
  refine continuousAt_finset_sum_secondForm Finset.univ (fun (c : Fin l) q =>
    (g q)⁻¹ b c * ⟪linkChartVector x c q, E⟫_ℝ) ?_
  intro c _
  exact (hinv c).mul ((hvec c).inner continuousAt_const)

/-- The second-form components in the projected ambient directions are
continuous on the chart domain. -/
theorem LinkAtlas.continuous_linkSecondFormFrame
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (a b : Fin d) :
    Continuous (fun p : (A.param i).source => linkSecondFormFrame A i p a b) := by
  classical
  rw [continuous_iff_continuousAt]
  intro p
  let x := A.param i
  let f (q : Vec l) : Vec d := (x q).val
  have hf : ContDiffAt ℝ 2 f p.val :=
    (A.smooth_param i 2).contDiffAt (x.open_source.mem_nhds p.property)
  have hD : ContDiffAt ℝ 1 (fderiv ℝ f) p.val :=
    hf.fderiv_right (by norm_num)
  have hvec (j : Fin l) : ContDiffAt ℝ 1 (linkChartVector x j) p.val := by
    change ContDiffAt ℝ 1
      (fun q => fderiv ℝ f q (EuclideanSpace.single j 1)) p.val
    exact hD.clm_apply contDiffAt_const
  have hsecond (h j : Fin l) :
      ContDiffAt ℝ 0 (chartPartial h (linkChartVector x j)) p.val := by
    have hDj : ContDiffAt ℝ 0 (fderiv ℝ (linkChartVector x j)) p.val :=
      (hvec j).fderiv_right (by norm_num)
    change ContDiffAt ℝ 0
      (fun q => fderiv ℝ (linkChartVector x j) q (EuclideanSpace.single h 1)) p.val
    exact hDj.clm_apply contDiffAt_const
  let project (q : Vec l) : Vec d →L[ℝ] Vec d :=
    (sphericalNormalFiber Γ (x q)).starProjection
  have hproject : ContDiffAt ℝ 0 project p.val :=
    A.contDiffAt_sphericalNormalProjection hsphere p.property 0
  let coord (h j : Fin l) (q : Vec l) : Vec d :=
    project q (chartPartial h (linkChartVector x j) q)
  have hcoord (h j : Fin l) : ContinuousAt (coord h j) p.val :=
    (hproject.clm_apply (hsecond h j)).continuousAt
  have hcoeff (h : Fin l) (c : Fin d) :
      ContinuousAt (fun q => projectedChartCoeff x q h c) p.val :=
    continuousAt_secondFormChartCoeff A i p.property (fun j => (hvec j).continuousAt) h c
  let summand (h j : Fin l) (q : Vec l) : Vec d :=
    (projectedChartCoeff x q h a * projectedChartCoeff x q j b) • coord h j q
  have hsummand (h j : Fin l) : ContinuousAt (summand h j) p.val :=
    ((hcoeff h a).mul (hcoeff j b)).smul (hcoord h j)
  have hframe : ContinuousAt (fun q => ∑ h : Fin l, ∑ j : Fin l, summand h j q) p.val := by
    refine continuousAt_finset_sum_secondForm Finset.univ
      (fun h q => ∑ j : Fin l, summand h j q) ?_
    intro h _
    exact continuousAt_finset_sum_secondForm Finset.univ (summand h) (fun j _ => hsummand h j)
  change ContinuousAt (fun q : (A.param i).source =>
    ∑ h : Fin l, ∑ j : Fin l, summand h j q.val) p
  exact hframe.comp continuous_subtype_val.continuousAt

end Schauder
