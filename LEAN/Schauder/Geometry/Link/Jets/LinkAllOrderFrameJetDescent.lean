import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetOverlap
import Schauder.Geometry.Link.Jets.LinkFirstFrameJetDescent
import Schauder.Geometry.Link.Jets.LinkChartJetSmooth

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

private theorem continuousAt_finset_sum_frameJet
    {X ι Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {p : X}
    (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ b ∈ s, ContinuousAt (f b) p) :
    ContinuousAt (fun q => ∑ b ∈ s, f b q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact continuousAt_const
  | insert b s hb ih =>
    simp only [Finset.sum_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).add
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))

private theorem continuousAt_finset_prod_frameJet
    {X ι : Type*} [TopologicalSpace X] {p : X}
    (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ b ∈ s, ContinuousAt (f b) p) :
    ContinuousAt (fun q => ∏ b ∈ s, f b q) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact continuousAt_const
  | insert b s hb ih =>
    simp only [Finset.prod_insert hb]
    exact (hf b (Finset.mem_insert_self b s)).mul
      (ih fun c hc => hf c (Finset.mem_insert_of_mem hc))

private theorem continuousAt_projectedChartCoeff
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source)
    (b : Fin l) (a : Fin d) :
    ContinuousAt (fun q => projectedChartCoeff (A.param i) q b a) p := by
  classical
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hnear := x.open_source.mem_nhds hp
  have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
    ((A.smooth_param i 1).contDiffAt hnear).fderiv_right (by norm_num)
  have hvec (c : Fin l) : ContinuousAt (linkChartVector x c) p := by
    change ContinuousAt (fun q =>
      fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single c 1)) p
    exact (hD.clm_apply contDiffAt_const).continuousAt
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
        continuousAt_finset_prod_frameJet Finset.univ factor (fun c _ => hM (σ c) c)
      have hsign : ContinuousAt (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
        continuousAt_const
      apply (hsign.mul hterm).congr_of_eventuallyEq
      exact Filter.Eventually.of_forall fun q => by
        simp only [summand, factor, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
    simp only [Matrix.det_apply]
    change ContinuousAt (fun q => ∑ σ : Equiv.Perm (Fin l), summand q σ) p
    exact continuousAt_finset_sum_frameJet Finset.univ (fun σ q => summand q σ)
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
  refine continuousAt_finset_sum_frameJet Finset.univ (fun (c : Fin l) q =>
    (g q)⁻¹ b c * ⟪linkChartVector x c q, E⟫_ℝ) ?_
  intro c _
  exact (hinv c).mul ((hvec c).inner continuousAt_const)

/-- Each projected ambient-frame component of a smooth spherical normal jet descends continuously to the link. -/
theorem LinkAtlas.exists_continuous_linkFrameJet_all_orders
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (j : ℕ) (a : Fin j → Fin d) :
    ∃ F : Γ → Vec d, Continuous F ∧
      ∀ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
        F ((A.param i) p) = linkFrameJet (A.param i) u.val j a p := by
  classical
  let chart (θ : Γ) : Fin A.count := (A.covers θ).choose
  have hchart (θ : Γ) : θ ∈ (A.param (chart θ)).target :=
    (A.covers θ).choose_spec
  let F (θ : Γ) : Vec d :=
    linkFrameJet (A.param (chart θ)) u.val j a ((A.param (chart θ)).symm θ)
  have hF (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
      F ((A.param i) p) = linkFrameJet (A.param i) u.val j a p := by
    let θ := (A.param i) p
    exact A.linkFrameJet_eq_on_overlap hsphere u (chart θ) i
      ((A.param (chart θ)).map_target (hchart θ)) hp
      ((A.param (chart θ)).right_inv (hchart θ)) j a
  have hframe (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) :
      ContinuousAt (fun q => linkFrameJet (A.param i) u.val j a q) p := by
    let x := A.param i
    have hnear := x.open_source.mem_nhds hp
    let weight (I : Fin j → Fin l) (q : Vec l) : ℝ :=
      ∏ b : Fin j, projectedChartCoeff x q (I b) (a b)
    have hweight (I : Fin j → Fin l) : ContinuousAt (weight I) p :=
      continuousAt_finset_prod_frameJet Finset.univ
        (fun b q => projectedChartCoeff x q (I b) (a b))
        (fun b _ => continuousAt_projectedChartCoeff A i hp (I b) (a b))
    let summand (I : Fin j → Fin l) (q : Vec l) : Vec d :=
      weight I q • linkChartJet x u.val j q I
    have hsummand (I : Fin j → Fin l) : ContinuousAt (summand I) p := by
      have hjet : ContinuousAt (fun q => linkChartJet x u.val j q I) p :=
        ((A.contDiffOn_linkChartJet hsphere u i j I 0).continuousOn p hp).continuousAt hnear
      exact (hweight I).smul hjet
    change ContinuousAt (fun q => ∑ I : Fin j → Fin l, summand I q) p
    exact continuousAt_finset_sum_frameJet Finset.univ summand (fun I _ => hsummand I)
  refine ⟨F, continuous_iff_continuousAt.mpr ?_, hF⟩
  intro θ
  let i := chart θ
  have hi : θ ∈ (A.param i).target := hchart θ
  have hp : (A.param i).symm θ ∈ (A.param i).source := (A.param i).map_target hi
  have hlocal : ContinuousAt (fun η : Γ =>
      linkFrameJet (A.param i) u.val j a ((A.param i).symm η)) θ :=
    (hframe i hp).comp ((A.param i).continuousAt_symm hi)
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [(A.param i).open_target.mem_nhds hi] with η hη
  have he := hF i ((A.param i).symm η) ((A.param i).map_target hη)
  rw [(A.param i).right_inv hη] at he
  first
  | exact he
  | exact he.symm

end Schauder
