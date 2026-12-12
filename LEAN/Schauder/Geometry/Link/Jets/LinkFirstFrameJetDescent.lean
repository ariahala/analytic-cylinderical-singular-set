import Schauder.Geometry.Link.Jets.LinkFirstFrameJetOverlap
import Schauder.Geometry.Link.Jets.LinkChartJetSmooth

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

private theorem continuousAt_finset_sum_aux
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

/-- Each first covariant jet component in a fixed ambient frame direction descends to a continuous field on the link. -/
theorem LinkAtlas.exists_continuous_linkFrameJet_one
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (a : Fin d) :
    ∃ F : Γ → Vec d, Continuous F ∧
      ∀ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
        F ((A.param i) p) = linkFrameJet (A.param i) u.val 1 (fun _ => a) p := by
  classical
  let chart (θ : Γ) : Fin A.count := (A.covers θ).choose
  have hchart (θ : Γ) : θ ∈ (A.param (chart θ)).target :=
    (A.covers θ).choose_spec
  let F (θ : Γ) : Vec d :=
    linkFrameJet (A.param (chart θ)) u.val 1 (fun _ => a)
      ((A.param (chart θ)).symm θ)
  have hF (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
      F ((A.param i) p) = linkFrameJet (A.param i) u.val 1 (fun _ => a) p := by
    let θ := (A.param i) p
    exact A.linkFrameJet_one_eq_on_overlap hsphere u (chart θ) i
      ((A.param (chart θ)).map_target (hchart θ)) hp
      ((A.param (chart θ)).right_inv (hchart θ)) (fun _ => a)
  have hframe (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) :
      ContinuousAt (fun q => linkFrameJet (A.param i) u.val 1 (fun _ => a) q) p := by
    let x := A.param i
    let g (q : Vec l) := linkChartMetric x q
    have hnear := x.open_source.mem_nhds hp
    have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
      ((A.smooth_param i 1).contDiffAt hnear).fderiv_right (by norm_num)
    have hvec (b : Fin l) : ContinuousAt (linkChartVector x b) p := by
      change ContinuousAt (fun q =>
        fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single b 1)) p
      exact (hD.clm_apply contDiffAt_const).continuousAt
    have hg (b c : Fin l) : ContinuousAt (fun q => g q b c) p :=
      (hvec b).inner (hvec c)
    have hprod (s : Finset (Fin l)) (f : Fin l → Vec l → ℝ)
        (hf : ∀ j ∈ s, ContinuousAt (f j) p) :
        ContinuousAt (fun q => ∏ j ∈ s, f j q) p := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty]
        exact continuousAt_const
      | insert j s hj ih =>
        simp only [Finset.prod_insert hj]
        exact (hf j (Finset.mem_insert_self j s)).mul
          (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    have hdet (M : Vec l → Matrix (Fin l) (Fin l) ℝ)
        (hM : ∀ b c, ContinuousAt (fun q => M q b c) p) :
        ContinuousAt (fun q => (M q).det) p := by
      let summand (q : Vec l) (σ : Equiv.Perm (Fin l)) : ℝ :=
        Equiv.Perm.sign σ • ∏ j : Fin l, M q (σ j) j
      have hsummand (σ : Equiv.Perm (Fin l)) :
          ContinuousAt (fun q => summand q σ) p := by
        let factor (j : Fin l) (q : Vec l) : ℝ := M q (σ j) j
        have hterm : ContinuousAt (fun q => ∏ j : Fin l, factor j q) p := by
          refine hprod Finset.univ factor ?_
          intro j _
          exact hM (σ j) j
        have hsign : ContinuousAt (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
          continuousAt_const
        apply (hsign.mul hterm).congr_of_eventuallyEq
        exact Filter.Eventually.of_forall fun q => by
          simp only [summand, factor, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
      simp only [Matrix.det_apply]
      change ContinuousAt (fun q => ∑ σ : Equiv.Perm (Fin l), summand q σ) p
      exact continuousAt_finset_sum_aux Finset.univ (fun σ q => summand q σ)
        (fun σ _ => hsummand σ)
    have hadj (b c : Fin l) : ContinuousAt (fun q => (g q).adjugate b c) p := by
      simp only [Matrix.adjugate_apply]
      refine hdet _ ?_
      intro j k
      by_cases hj : j = c
      · let row : Fin l → ℝ := Pi.single b 1
        change ContinuousAt (fun q => ((g q).updateRow c row) j k) p
        have hconst : ContinuousAt (fun _ : Vec l => row k) p := continuousAt_const
        simpa [Matrix.updateRow, Function.update, hj] using hconst
      · simpa [Matrix.updateRow, Function.update, hj, Ne.symm hj] using hg j k
    have hne : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric hp).det_pos
    have hinv (b c : Fin l) : ContinuousAt (fun q => (g q)⁻¹ b c) p := by
      change ContinuousAt (fun q => Ring.inverse (g q).det * (g q).adjugate b c) p
      have hrecip : ContinuousAt (fun q => (g q).det⁻¹) p :=
        (hdet g hg).inv₀ hne
      have h : ContinuousAt (fun q => (g q).det⁻¹ * (g q).adjugate b c) p :=
        hrecip.mul (hadj b c)
      simpa only [Ring.inverse_eq_inv'] using h
    let E : Vec d := EuclideanSpace.single a 1
    have hcoeff (b : Fin l) :
        ContinuousAt (fun q => projectedChartCoeff x q b a) p := by
      refine continuousAt_finset_sum_aux Finset.univ (fun (c : Fin l) q =>
        (g q)⁻¹ b c * ⟪linkChartVector x c q, E⟫_ℝ) ?_
      intro c _
      exact (hinv b c).mul ((hvec c).inner continuousAt_const)
    let summand (q : Vec l) (I : Fin 1 → Fin l) : Vec d :=
      projectedChartCoeff x q (I 0) a • linkChartJet x u.val 1 q I
    have hsummand (I : Fin 1 → Fin l) : ContinuousAt (fun q => summand q I) p := by
      have hjet : ContinuousAt (fun q => linkChartJet x u.val 1 q I) p :=
        ((A.contDiffOn_linkChartJet hsphere u i 1 I 0).continuousOn p hp).continuousAt hnear
      exact (hcoeff (I 0)).smul hjet
    simp only [linkFrameJet, Fin.prod_univ_one]
    change ContinuousAt (fun q => ∑ I : Fin 1 → Fin l, summand q I) p
    exact continuousAt_finset_sum_aux Finset.univ (fun I q => summand q I)
      (fun I _ => hsummand I)
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, hF⟩
  intro θ
  let i := chart θ
  have hi : θ ∈ (A.param i).target := hchart θ
  have hp : (A.param i).symm θ ∈ (A.param i).source := (A.param i).map_target hi
  have hlocal : ContinuousAt (fun η : Γ =>
      linkFrameJet (A.param i) u.val 1 (fun _ => a) ((A.param i).symm η)) θ :=
    (hframe i hp).comp ((A.param i).continuousAt_symm hi)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(A.param i).open_target.mem_nhds hi] with η hη
  have he := hF i ((A.param i).symm η) ((A.param i).map_target hη)
  rw [(A.param i).right_inv hη] at he
  first
  | exact he
  | exact he.symm

end Schauder
