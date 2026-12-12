import Schauder.Geometry.Link.Jacobi.LinkSquaredValueFrameTrace
import Schauder.Geometry.Link.Jacobi.LinkScalarGreen
import Schauder.Geometry.Link.Charts.LinkCoordinateHessian
import Schauder.Geometry.Link.Sobolev.LinkAllOrderWeightedJetMemLp
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Schauder

open Bundle MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem mem_roughEnergyCellImage (A : LinkAtlas l Γ)
    {i : Fin A.count} {θ : Γ} :
    θ ∈ (A.param i) '' A.integrationCell i ↔
      θ ∈ (A.param i).target ∧ ∀ j : Fin A.count, j < i → θ ∉ (A.param j).target := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(A.param i).map_source hp.1, hp.2⟩
  · rintro ⟨hθ, h⟩
    have heq := (A.param i).right_inv hθ
    refine ⟨(A.param i).symm θ, ⟨(A.param i).map_target hθ, ?_⟩, heq⟩
    simpa only [heq] using h

private theorem measurableSet_roughEnergyCellImage (A : LinkAtlas l Γ) (i : Fin A.count) :
    MeasurableSet ((A.param i) '' A.integrationCell i) := by
  have heq : (A.param i) '' A.integrationCell i =
      (A.param i).target \ ⋃ j : {j : Fin A.count // j < i}, (A.param j.val).target := by
    ext θ
    rw [mem_roughEnergyCellImage A]
    simp only [Set.mem_sdiff, mem_iUnion]
    exact and_congr_right fun _ => ⟨fun h ⟨j, hj⟩ => h j.val j.property hj,
      fun h j hj hθ => h ⟨⟨j, hj⟩, hθ⟩⟩
  rw [heq]
  exact (A.param i).open_target.measurableSet.diff
    (isOpen_iUnion fun j : {j : Fin A.count // j < i} => (A.param j.val).open_target).measurableSet

private theorem pairwiseDisjoint_roughEnergyCellImage (A : LinkAtlas l Γ) :
    Pairwise (Function.onFun Disjoint (fun i => (A.param i) '' A.integrationCell i)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro θ hi hj
  have hi' := (mem_roughEnergyCellImage A).mp hi
  have hj' := (mem_roughEnergyCellImage A).mp hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact hj'.2 i h hi'.1
  · exact hi'.2 j h hj'.1

private theorem iUnion_roughEnergyCellImage (A : LinkAtlas l Γ) :
    (⋃ i, (A.param i) '' A.integrationCell i) = univ := by
  classical
  apply eq_univ_of_forall
  intro θ
  let S := Finset.univ.filter fun i : Fin A.count => θ ∈ (A.param i).target
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := A.covers θ
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let i := S.min' hS
  refine mem_iUnion.mpr ⟨i, (mem_roughEnergyCellImage A).mpr ⟨?_, ?_⟩⟩
  · exact (Finset.mem_filter.mp (S.min'_mem hS)).2
  · intro j hj hθ
    exact hj.not_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩))

private theorem frameJet_value (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : Vec l) :
    linkFrameJet (A.param i) u.val 0 Fin.elim0 p = (u.val ((A.param i) p)).val := by
  simp [linkFrameJet, linkChartJet]

private theorem weightedJet_on_roughEnergyCell (A : LinkAtlas l Γ)
    (u : SmoothNormalSection A) {s : ℕ} (t : LinkJetIndex A s) {p : Vec l}
    (hp : p ∈ A.integrationCell t.2.1) :
    weightedJetComponent A u t p =
      Real.sqrt (Real.sqrt (linkChartMetric (A.param t.2.1) p).det) •
        linkFrameJet (A.param t.2.1) u.val t.1.val t.2.2 p := by
  unfold weightedJetComponent
  rw [Set.indicator_of_mem hp]

private theorem integrableOn_roughEnergyTerms (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) (i : Fin A.count) :
    let x := A.param i
    let D (p : Vec l) := Real.sqrt (linkChartMetric x p).det
    IntegrableOn (fun p => D p * ∑ a : Fin d, ‖linkFrameJet x u.val 1 (fun _ => a) p‖ ^ 2)
        (A.integrationCell i) (volume : Measure (Vec l)) ∧
      IntegrableOn (fun p => D p * ∑ a : Fin d,
        ⟪(u.val (x p)).val, linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ)
        (A.integrationCell i) (volume : Measure (Vec l)) := by
  intro x D
  let μ : Measure (Vec l) := volume
  let S := A.integrationCell i
  let t₀ : LinkJetIndex A 0 := ⟨0, i, Fin.elim0⟩
  let t₁ (a : Fin d) : LinkJetIndex A 1 := ⟨1, i, fun _ => a⟩
  let t₂ (a : Fin d) : LinkJetIndex A 2 := ⟨2, i, fun _ => a⟩
  have hcell : MeasurableSet S := A.measurableSet_integrationCell i
  have hLp {s : ℕ} (t : LinkJetIndex A s) : MemLp (weightedJetComponent A u t) 2 μ :=
    A.memLp_weightedJetComponent_all_orders hsphere u t
  have hsq {s : ℕ} (t : LinkJetIndex A s) :
      Integrable (fun p => ‖weightedJetComponent A u t p‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hLp t).aestronglyMeasurable).mp (hLp t)
  have hE (a : Fin d) : Integrable
      (fun p => D p * ‖linkFrameJet x u.val 1 (fun _ => a) p‖ ^ 2) (μ.restrict S) := by
    have h : Integrable (fun p => ‖weightedJetComponent A u (t₁ a) p‖ ^ 2)
        (μ.restrict S) := (hsq (t₁ a)).integrableOn
    refine h.congr ?_
    filter_upwards [ae_restrict_mem hcell] with p hp
    rw [weightedJet_on_roughEnergyCell A u (t₁ a) hp]
    change ‖Real.sqrt (D p) • linkFrameJet x u.val 1 (fun _ => a) p‖ ^ 2 = _
    simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (show 0 ≤ D p from Real.sqrt_nonneg _)]
  have hP (a : Fin d) : Integrable
      (fun p => D p * ⟪(u.val (x p)).val, linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ)
      (μ.restrict S) := by
    let f := weightedJetComponent A u t₀
    let g := weightedJetComponent A u (t₂ a)
    have hf : AEStronglyMeasurable f μ := (hLp t₀).aestronglyMeasurable
    have hg : AEStronglyMeasurable g μ := (hLp (t₂ a)).aestronglyMeasurable
    have hfg : Integrable (fun p => ⟪f p, g p⟫_ℝ) μ := by
      refine ((hsq t₀).add (hsq (t₂ a))).mono' ?_ ?_
      · first
        | exact hf.inner hg
        | exact hf.inner ℝ hg
        | exact (show Continuous (fun z : Vec d × Vec d => ⟪z.1, z.2⟫_ℝ) from
            continuous_fst.inner continuous_snd).comp_aestronglyMeasurable (hf.prodMk hg)
      · filter_upwards with p
        change ‖⟪f p, g p⟫_ℝ‖ ≤ ‖f p‖ ^ 2 + ‖g p‖ ^ 2
        calc
          ‖⟪f p, g p⟫_ℝ‖ ≤ ‖f p‖ * ‖g p‖ := by
            first
            | exact norm_inner_le_norm _ _
            | simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm (f p) (g p)
          _ ≤ ‖f p‖ ^ 2 + ‖g p‖ ^ 2 := by
            have hdiff : 0 ≤ (‖f p‖ - ‖g p‖) ^ 2 := sq_nonneg _
            have hsum : 0 ≤ ‖f p‖ ^ 2 + ‖g p‖ ^ 2 :=
              add_nonneg (sq_nonneg _) (sq_nonneg _)
            nlinarith only [hdiff, hsum]
    have h : Integrable (fun p => ⟪f p, g p⟫_ℝ) (μ.restrict S) := hfg.integrableOn
    refine h.congr ?_
    filter_upwards [ae_restrict_mem hcell] with p hp
    change ⟪weightedJetComponent A u t₀ p, weightedJetComponent A u (t₂ a) p⟫_ℝ = _
    rw [weightedJet_on_roughEnergyCell A u t₀ hp, weightedJet_on_roughEnergyCell A u (t₂ a) hp]
    change ⟪Real.sqrt (D p) • linkFrameJet x u.val 0 Fin.elim0 p,
      Real.sqrt (D p) • linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ = _
    rw [frameJet_value A u i p, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      ← pow_two, Real.sq_sqrt (show 0 ≤ D p from Real.sqrt_nonneg _)]
  have hsum (F : Fin d → Vec l → ℝ) (hF : ∀ a, Integrable (F a) (μ.restrict S))
      (s : Finset (Fin d)) : Integrable (fun p => ∑ a ∈ s, F a p) (μ.restrict S) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hadd := (hF a).add ih
      change Integrable (fun p => F a p + ∑ b ∈ s, F b p) (μ.restrict S) at hadd
      simpa only [Finset.sum_insert ha] using hadd
  constructor
  · change Integrable (fun p => D p * ∑ a : Fin d, ‖linkFrameJet x u.val 1 (fun _ => a) p‖ ^ 2)
      (μ.restrict S)
    simp_rw [Finset.mul_sum]
    exact hsum _ hE Finset.univ
  · change Integrable (fun p => D p * ∑ a : Fin d,
      ⟪(u.val (x p)).val, linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ) (μ.restrict S)
    simp_rw [Finset.mul_sum]
    exact hsum _ hP Finset.univ

private theorem scalarLaplacian_sq_value_param (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (hf : letI := A.chartedSpace
          ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 (fun θ => ‖(u.val θ).val‖ ^ 2))
    (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
    let x := A.param i
    A.scalarLaplacian (fun θ => ‖(u.val θ).val‖ ^ 2) (x p) =
      2 * ((∑ a : Fin d, ‖linkFrameJet x u.val 1 (fun _ => a) p‖ ^ 2) +
        ∑ a : Fin d, ⟪(u.val (x p)).val, linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ) := by
  intro x
  let f (θ : Γ) := ‖(u.val θ).val‖ ^ 2
  let K (ab : Fin l × Fin l) :=
    (linkChartMetric x p)⁻¹ ab.1 ab.2 *
      (chartPartial ab.1 (chartPartial ab.2 (f ∘ x)) p -
        ∑ c : Fin l, linkChristoffel x p ab.1 ab.2 c * chartPartial c (f ∘ x) p)
  calc
    A.scalarLaplacian f (x p) = ∑ J : Fin 2 → Fin l, K (J 0, J 1) :=
      A.scalarLaplacian_param hf hp
    _ = ∑ ab : Fin l × Fin l, K ab :=
      (Fintype.sum_equiv (finTwoArrowEquiv (Fin l)).symm K
        (fun J => K (J 0, J 1)) (fun ⟨a, b⟩ => rfl)).symm
    _ = ∑ a : Fin l, ∑ b : Fin l, K (a, b) := Fintype.sum_prod_type K
    _ = 2 * ((∑ a : Fin d, ‖linkFrameJet x u.val 1 (fun _ => a) p‖ ^ 2) +
          ⟪(u.val (x p)).val, ∑ a : Fin d, linkFrameJet x u.val 2 (fun _ => a) p⟫_ℝ) :=
      A.squared_value_chart_trace_eq_frame_energy hsphere u i p hp
    _ = _ := by simp only [inner_sum]

/-- For a smooth normal section, the integrated pairing with the negative
connection Laplacian is the first covariant derivative energy. -/
theorem LinkAtlas.integral_linkFrameJet_rough_energy
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) :
    (∑ i : Fin A.count, ∫ p in A.integrationCell i,
      Real.sqrt (linkChartMetric (A.param i) p).det *
        (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2)
      ∂(volume : Measure (Vec l))) =
    -(∑ i : Fin A.count, ∫ p in A.integrationCell i,
      Real.sqrt (linkChartMetric (A.param i) p).det *
        (∑ a : Fin d, ⟪(u.val ((A.param i) p)).val,
          linkFrameJet (A.param i) u.val 2 (fun _ => a) p⟫_ℝ)
      ∂(volume : Measure (Vec l))) := by
  letI := A.chartedSpace
  letI := A.isManifold
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  letI : IsFiniteMeasure A.riemannianVolume := by
    letI : Bundle.RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
      ⟨A.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
    letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
      (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  let f (θ : Γ) := ‖(u.val θ).val‖ ^ 2
  let L := A.scalarLaplacian f
  let μ : Measure (Vec l) := volume
  obtain ⟨F₀, hF₀, hchart₀⟩ := A.exists_continuous_linkFrameJet_all_orders hsphere u 0 Fin.elim0
  have hvalue (θ : Γ) : F₀ θ = (u.val θ).val := by
    obtain ⟨i, hi⟩ := A.covers θ
    let p := (A.param i).symm θ
    have hp : p ∈ (A.param i).source := (A.param i).map_target hi
    have hθ : (A.param i) p = θ := (A.param i).right_inv hi
    calc
      F₀ θ = F₀ ((A.param i) p) := congrArg F₀ hθ.symm
      _ = linkFrameJet (A.param i) u.val 0 Fin.elim0 p := hchart₀ i p hp
      _ = (u.val ((A.param i) p)).val := frameJet_value A u i p
      _ = (u.val θ).val := congrArg (fun z : Γ => (u.val z).val) hθ
  have hfcont : Continuous f := by
    have heq : f = fun θ => ‖F₀ θ‖ ^ 2 :=
      funext fun θ => congrArg (fun v : Vec d => ‖v‖ ^ 2) (hvalue θ).symm
    rw [heq]
    exact hF₀.norm.pow 2
  have hf : ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 f := by
    intro θ
    let i := (A.covers θ).choose
    let x := A.param i
    let p := x.symm θ
    have hp : p ∈ x.source := x.map_target (A.covers θ).choose_spec
    apply contMDiffAt_iff.mpr
    refine ⟨hfcont.continuousAt, ?_⟩
    change ContDiffWithinAt ℝ 2 (fun q : Vec l => ‖(u.val (x q)).val‖ ^ 2) _ p
    have hU : ContDiffAt ℝ 2 (fun q : Vec l => (u.val (x q)).val) p :=
      (u.property i 2).contDiffAt (x.open_source.mem_nhds hp)
    apply ContDiffAt.contDiffWithinAt
    first
    | exact hU.norm_sq
    | simpa only [real_inner_self_eq_norm_sq] using hU.inner hU
    | simpa only [real_inner_self_eq_norm_sq] using hU.inner ℝ hU
  have hone : ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 (fun _ : Γ => (1 : ℝ)) := contMDiff_const
  have hlap_one (θ : Γ) : A.scalarLaplacian (fun _ : Γ => (1 : ℝ)) θ = 0 := by
    obtain ⟨i, hi⟩ := A.covers θ
    let p := (A.param i).symm θ
    have hp : p ∈ (A.param i).source := (A.param i).map_target hi
    have hpartial (a : Fin l) (c : ℝ) :
        chartPartial a (fun _ : Vec l => c) = (fun _ => 0) := by
      funext q
      simp [chartPartial]
    have hchart : A.scalarLaplacian (fun _ : Γ => (1 : ℝ)) ((A.param i) p) = 0 := by
      have h := A.scalarLaplacian_param hone hp
      dsimp only at h
      rw [h]
      simp only [Function.comp_def, hpartial, mul_zero, Finset.sum_const_zero, sub_zero]
    exact (congrArg (A.scalarLaplacian (fun _ : Γ => (1 : ℝ)))
      ((A.param i).right_inv hi).symm).trans hchart
  have hzero : (∫ θ, L θ ∂A.riemannianVolume) = 0 := by
    simpa only [L, one_mul, hlap_one, zero_mul, integral_zero] using
      A.integral_mul_scalarLaplacian_eq hone hf

  -- The frame components descend continuously to the compact link.
  choose F₁ hF₁ hchart₁ using fun a : Fin d =>
    A.exists_continuous_linkFrameJet_all_orders hsphere u 1 (fun _ => a)
  choose F₂ hF₂ hchart₂ using fun a : Fin d =>
    A.exists_continuous_linkFrameJet_all_orders hsphere u 2 (fun _ => a)
  let J (θ : Γ) := 2 * ((∑ a : Fin d, ‖F₁ a θ‖ ^ 2) + ∑ a : Fin d, ⟪F₀ θ, F₂ a θ⟫_ℝ)
  have hLap (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
      L ((A.param i) p) =
        2 * ((∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2) +
          ∑ a : Fin d, ⟪(u.val ((A.param i) p)).val,
            linkFrameJet (A.param i) u.val 2 (fun _ => a) p⟫_ℝ) :=
    scalarLaplacian_sq_value_param A hsphere u hf i p hp
  have hLJ : L = J := by
    funext θ
    obtain ⟨i, hi⟩ := A.covers θ
    let p := (A.param i).symm θ
    have hp : p ∈ (A.param i).source := (A.param i).map_target hi
    have h₁ (a : Fin d) := hchart₁ a i p hp
    have h₂ (a : Fin d) := hchart₂ a i p hp
    calc
      L θ = L ((A.param i) p) := congrArg L ((A.param i).right_inv hi).symm
      _ = J ((A.param i) p) := by rw [hLap i p hp]; simp only [J, h₁, h₂, hvalue]
      _ = J θ := congrArg J ((A.param i).right_inv hi)
  have hL : Integrable L A.riemannianVolume := by
    have hsum (G : Fin d → Γ → ℝ) (hG : ∀ a, Continuous (G a)) (s : Finset (Fin d)) :
        Continuous (fun θ => ∑ a ∈ s, G a θ) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using (continuous_const :
          Continuous (fun _ : Γ => (0 : ℝ)))
      | insert a s ha ih =>
        have hfun : (fun θ => ∑ b ∈ insert a s, G b θ) =
            G a + fun θ => ∑ b ∈ s, G b θ := by
          funext θ
          rw [Finset.sum_insert ha] <;> rfl
        rw [hfun]
        exact (hG a).add ih
    have hE := hsum (fun a θ => ‖F₁ a θ‖ ^ 2) (fun a => (hF₁ a).norm.pow 2) Finset.univ
    have hP := hsum (fun a θ => ⟪F₀ θ, F₂ a θ⟫_ℝ)
      (fun a => hF₀.inner (hF₂ a)) Finset.univ
    have hJ : Continuous J :=
      (continuous_const : Continuous (fun _ : Γ => (2 : ℝ))).mul (hE.add hP)
    rw [hLJ]
    exact hJ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace J)

  let E (i : Fin A.count) (p : Vec l) :=
    Real.sqrt (linkChartMetric (A.param i) p).det *
      (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2)
  let P (i : Fin A.count) (p : Vec l) :=
    Real.sqrt (linkChartMetric (A.param i) p).det *
      (∑ a : Fin d, ⟪(u.val ((A.param i) p)).val,
        linkFrameJet (A.param i) u.val 2 (fun _ => a) p⟫_ℝ)
  have hcell (i : Fin A.count) :
      (∫ θ in (A.param i) '' A.integrationCell i, L θ ∂A.riemannianVolume) =
        2 * ((∫ p in A.integrationCell i, E i p ∂μ) + ∫ p in A.integrationCell i, P i p ∂μ) := by
    have hS := A.measurableSet_integrationCell i
    have hsub : A.integrationCell i ⊆ (A.param i).source := fun _ hp => hp.1
    have hInt : Integrable (E i) (μ.restrict (A.integrationCell i)) ∧
        Integrable (P i) (μ.restrict (A.integrationCell i)) :=
      integrableOn_roughEnergyTerms A hsphere u i
    rw [A.setIntegral_riemannianVolume_param_image hS hsub L]
    calc
      _ = ∫ p in A.integrationCell i, 2 * (E i p + P i p) ∂μ := by
        apply setIntegral_congr_fun hS
        intro p hp
        change Real.sqrt (linkChartMetric (A.param i) p).det * L ((A.param i) p) =
          2 * (E i p + P i p)
        rw [hLap i p (hsub hp)]
        dsimp only [E, P]
        ring
      _ = _ := by rw [integral_const_mul, integral_add hInt.1 hInt.2]
  have hsum :
      (∑ i : Fin A.count, ∫ θ in (A.param i) '' A.integrationCell i,
        L θ ∂A.riemannianVolume) = 0 := by
    rw [← integral_iUnion_fintype (measurableSet_roughEnergyCellImage A)
      (pairwiseDisjoint_roughEnergyCellImage A) (fun _ => hL.integrableOn),
      iUnion_roughEnergyCellImage A, setIntegral_univ, hzero]
  simp_rw [hcell] at hsum
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  change (∑ i : Fin A.count, ∫ p in A.integrationCell i, E i p ∂μ) =
    -(∑ i : Fin A.count, ∫ p in A.integrationCell i, P i p ∂μ)
  linarith only [hsum]

end Schauder
