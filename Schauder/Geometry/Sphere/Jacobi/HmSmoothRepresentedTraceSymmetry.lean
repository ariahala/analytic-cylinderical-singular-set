import Schauder.Geometry.Sphere.Jacobi.HmAngularChartTrace
import Schauder.Geometry.Sphere.Jacobi.HmTracedSecondJetSkewReduction
import Schauder.Geometry.Link.Jacobi.LinkAmbientGreen
import Schauder.Geometry.Link.Charts.LinkCoordinateHessian

namespace Schauder

open MeasureTheory
open Bundle
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

/-- On each integration cell, the represented skew pairing is the skew pairing
of the contracted chart jets times the chart volume density. -/
private theorem hm_represented_trace_skew_ae_cell
    (P : LinkAtlas 2 hmSphere) (U V : hmSphere → Vec 3)
    (u v : LinkJetL2 P 2)
    (hu : ∀ t : LinkJetIndex P 2, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (u t) x = hmWeightedJet P U t x)
    (hv : ∀ t : LinkJetIndex P 2, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (v t) x = hmWeightedJet P V t x)
    (i : Fin P.count) :
    ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (⟪(hmJetComponent P u 0 (Nat.zero_le 2) i Fin.elim0) x,
        ∑ a : Fin 3, (hmJetComponent P v 2 le_rfl i (fun _ => a)) x⟫_ℝ -
       ⟪∑ a : Fin 3, (hmJetComponent P u 2 le_rfl i (fun _ => a)) x,
        (hmJetComponent P v 0 (Nat.zero_le 2) i Fin.elim0) x⟫_ℝ) =
      (P.integrationCell i).indicator (fun p =>
        let g := linkChartMetric (P.param i) p
        let trace (W : hmSphere → Vec 3) :=
          ∑ I : Fin 2 → Fin 2, g⁻¹ (I 0) (I 1) • hmChartJet (P.param i) W 2 p I
        Real.sqrt g.det *
          (⟪U ((P.param i) p), trace V⟫_ℝ - ⟪trace U, V ((P.param i) p)⟫_ℝ)) x := by
  let z : LinkJetIndex P 2 :=
    ⟨⟨0, Nat.lt_succ_of_le (Nat.zero_le 2)⟩, i, Fin.elim0⟩
  let t (a : Fin 3) : LinkJetIndex P 2 :=
    ⟨⟨2, Nat.lt_succ_of_le le_rfl⟩, i, fun _ => a⟩
  have hu₂ : ∀ᵐ x ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
      (u (t a)) x = hmWeightedJet P U (t a) x :=
    ae_all_iff.mpr fun a => hu (t a)
  have hv₂ : ∀ᵐ x ∂(volume : Measure (Vec 2)), ∀ a : Fin 3,
      (v (t a)) x = hmWeightedJet P V (t a) x :=
    ae_all_iff.mpr fun a => hv (t a)
  filter_upwards [hu z, hv z, hu₂, hv₂] with x hux hvx huxt hvxt
  change (⟪(u z) x, ∑ a : Fin 3, (v (t a)) x⟫_ℝ -
    ⟪∑ a : Fin 3, (u (t a)) x, (v z) x⟫_ℝ) = _
  simp only [hux, hvx, huxt, hvxt]
  by_cases hx : x ∈ P.integrationCell i
  · rw [Set.indicator_of_mem hx]
    let g := linkChartMetric (P.param i) x
    let w := Real.sqrt (Real.sqrt g.det)
    let trace (W : hmSphere → Vec 3) :=
      ∑ I : Fin 2 → Fin 2, g⁻¹ (I 0) (I 1) • hmChartJet (P.param i) W 2 x I
    have hzero (W : hmSphere → Vec 3) :
        hmWeightedJet P W z x = w • W ((P.param i) x) := by
      simp [z, hmWeightedJet, hmChartJet, hx, w, g]
    have htrace (W : hmSphere → Vec 3) :
        (∑ a : Fin 3, hmWeightedJet P W (t a) x) = w • trace W :=
      P.sum_hmWeightedJet_two (s := 2) le_rfl W hx
    rw [hzero U, hzero V, htrace U, htrace V]
    change (⟪w • U ((P.param i) x), w • trace V⟫_ℝ -
      ⟪w • trace U, w • V ((P.param i) x)⟫_ℝ) =
      Real.sqrt g.det *
        (⟪U ((P.param i) x), trace V⟫_ℝ - ⟪trace U, V ((P.param i) x)⟫_ℝ)
    have hw : w * w = Real.sqrt g.det := by
      simpa only [w, pow_two] using Real.sq_sqrt (Real.sqrt_nonneg g.det)
    simp only [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hw, mul_sub]
  · rw [Set.indicator_of_notMem hx]
    have hzero (W : hmSphere → Vec 3) : hmWeightedJet P W z x = 0 := by
      simp only [z, hmWeightedJet, Set.indicator_of_notMem hx]
    simp [hzero U, hzero V]

private theorem hm_sum_two_indices (f : Fin 2 → Fin 2 → Vec 3) :
    (∑ I : Fin 2 → Fin 2, f (I 0) (I 1)) = ∑ i : Fin 2, ∑ j : Fin 2, f i j := by
  let e : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
    { toFun := fun I => (I 0, I 1)
      invFun := fun ij => ![ij.1, ij.2]
      left_inv := by
        intro I
        funext k
        fin_cases k <;> rfl
      right_inv := by
        rintro ⟨i, j⟩
        rfl }
  calc
    _ = ∑ ij : Fin 2 × Fin 2, f ij.1 ij.2 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := Fintype.sum_prod_type _

private theorem hm_sum_two_indices_of_tuple (f : (Fin 2 → Fin 2) → Vec 3) :
    (∑ I : Fin 2 → Fin 2, f I) = ∑ i : Fin 2, ∑ j : Fin 2, f ![i, j] := by
  calc
    (∑ I : Fin 2 → Fin 2, f I) = ∑ I : Fin 2 → Fin 2, f ![I 0, I 1] := by
      refine Finset.sum_congr rfl fun I _ => congrArg f ?_
      funext k
      fin_cases k <;> rfl
    _ = _ := hm_sum_two_indices (fun i j => f ![i, j])

private theorem hm_chartPartial_coord {f : Vec 2 → Vec 3} {p : Vec 2}
    (hf : DifferentiableAt ℝ f p) (i : Fin 2) (a : Fin 3) :
    chartPartial i f p a = chartPartial i (fun q => f q a) p := by
  let proj : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj a
  have hd : fderiv ℝ (fun q => f q a) p = proj.comp (fderiv ℝ f p) :=
    (proj.hasFDerivAt.comp p hf.hasFDerivAt).fderiv
  exact congrArg (fun L : Vec 2 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) hd.symm

private theorem hm_chartPartial_chartPartial_coord
    {f : Vec 2 → Vec 3} {s : Set (Vec 2)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) {p : Vec 2} (hp : p ∈ s)
    (i j : Fin 2) (a : Fin 3) :
    chartPartial i (chartPartial j f) p a =
      chartPartial i (fun q => chartPartial j (fun r => f r a) q) p := by
  have hfd : ContDiffOn ℝ 1 (fderiv ℝ f) s := by
    first
    | exact hf.fderiv_of_isOpen hs (by norm_num)
    | exact hf.fderiv_of_isOpen (by norm_num) hs
    | exact?
  have hd : DifferentiableAt ℝ (chartPartial j f) p := by
    have hdp := (hfd p hp).contDiffAt (hs.mem_nhds hp)
    have hd' := hdp.differentiableAt (by decide : (1 : WithTop ℕ∞) ≠ 0)
    unfold chartPartial
    fun_prop
  have heq : (fun q => chartPartial j f q a) =ᶠ[𝓝 p]
      (fun q => chartPartial j (fun r => f r a) q) := by
    filter_upwards [hs.mem_nhds hp] with q hq
    exact hm_chartPartial_coord
      ((hf.differentiableOn (by decide) q hq).differentiableAt (hs.mem_nhds hq)) j a
  calc
    chartPartial i (chartPartial j f) p a =
        chartPartial i (fun q => chartPartial j f q a) p :=
      hm_chartPartial_coord hd i a
    _ = chartPartial i (fun q => chartPartial j (fun r => f r a) q) p :=
      congrArg (fun L : Vec 2 →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) heq.fderiv_eq

private theorem hm_inner_eq_sum_mul (u v : Vec 3) :
    ⟪u, v⟫_ℝ = ∑ a : Fin 3, u a * v a := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

private theorem hm_contract_skew (g : Matrix (Fin 2) (Fin 2) ℝ)
    (u v : Vec 3) (J K : Fin 2 → Fin 2 → Vec 3) :
    (⟪∑ i : Fin 2, ∑ j : Fin 2, g i j • J i j, v⟫_ℝ -
      ⟪u, ∑ i : Fin 2, ∑ j : Fin 2, g i j • K i j⟫_ℝ) =
      ∑ i : Fin 2, ∑ j : Fin 2, g i j * (⟪J i j, v⟫_ℝ - ⟪u, K i j⟫_ℝ) := by
  simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
    mul_sub, Finset.sum_sub_distrib]

/-- The tangent projection corrections cancel in the pointwise skew pairing. -/
private theorem hm_trace_skew_eq_ambient_contract
    (P : LinkAtlas 2 hmSphere) (c : Fin P.count) (p : Vec 2)
    (hp : p ∈ (P.param c).source) (U V : hmSphere → Vec 3)
    (hU : ∀ θ : hmSphere, ⟪U θ, θ.val⟫_ℝ = 0)
    (hV : ∀ θ : hmSphere, ⟪V θ, θ.val⟫_ℝ = 0)
    (hUs : ContDiffOn ℝ 2 (fun q => U ((P.param c) q)) (P.param c).source)
    (hVs : ContDiffOn ℝ 2 (fun q => V ((P.param c) q)) (P.param c).source) :
    let x : Vec 2 → hmSphere := P.param c
    let g := linkChartMetric x p
    let trace (W : hmSphere → Vec 3) :=
      ∑ I : Fin 2 → Fin 2, g⁻¹ (I 0) (I 1) • hmChartJet x W 2 p I
    let D (W : hmSphere → Vec 3) (i j : Fin 2) :=
      chartPartial i (fun q => chartPartial j (fun r => W (x r)) q) p -
        ∑ b : Fin 2, linkChristoffel x p i j b • chartPartial b (fun q => W (x q)) p
    let contract (W : hmSphere → Vec 3) :=
      ∑ i : Fin 2, ∑ j : Fin 2, g⁻¹ i j • D W i j
    ⟪trace U, V (x p)⟫_ℝ - ⟪U (x p), trace V⟫_ℝ =
      ⟪contract U, V (x p)⟫_ℝ - ⟪U (x p), contract V⟫_ℝ := by
  intro x g trace D contract
  let J (W : hmSphere → Vec 3) (i j : Fin 2) := hmChartJet x W 2 p ![i, j]
  have htrace (W : hmSphere → Vec 3) :
      trace W = ∑ i : Fin 2, ∑ j : Fin 2, g⁻¹ i j • J W i j :=
    hm_sum_two_indices_of_tuple
      (fun I => g⁻¹ (I 0) (I 1) • hmChartJet x W 2 p I)
  calc
    _ = ∑ i : Fin 2, ∑ j : Fin 2, g⁻¹ i j *
        (⟪J U i j, V (x p)⟫_ℝ - ⟪U (x p), J V i j⟫_ℝ) := by
      rw [htrace U, htrace V]
      exact hm_contract_skew g⁻¹ (U (x p)) (V (x p)) (J U) (J V)
    _ = ∑ i : Fin 2, ∑ j : Fin 2, g⁻¹ i j *
        (⟪D U i j, V (x p)⟫_ℝ - ⟪U (x p), D V i j⟫_ℝ) :=
      P.hm_traced_secondJet_skew_eq_ambient c U V p hp hU hV hUs hVs
    _ = _ := (hm_contract_skew g⁻¹ (U (x p)) (V (x p)) (D U) (D V)).symm

private theorem hm_integral_eq_sum_chart_cells (P : LinkAtlas 2 hmSphere)
    (F : hmSphere → ℝ) (hF : Integrable F P.riemannianVolume) :
    (∫ θ, F θ ∂P.riemannianVolume) =
      ∑ i : Fin P.count, ∫ p in P.integrationCell i,
        Real.sqrt (linkChartMetric (P.param i) p).det * F ((P.param i) p) := by
  classical
  let S (i : Fin P.count) := (P.param i) '' P.integrationCell i
  have hmem (i : Fin P.count) (θ : hmSphere) :
      θ ∈ S i ↔ θ ∈ (P.param i).target ∧
        ∀ j : Fin P.count, j < i → θ ∉ (P.param j).target := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(P.param i).map_source hp.1, hp.2⟩
    · rintro ⟨hθ, hfirst⟩
      have he := (P.param i).right_inv hθ
      refine ⟨(P.param i).symm θ, ⟨(P.param i).map_target hθ, ?_⟩, he⟩
      simpa only [he] using hfirst
  have hmeas (i : Fin P.count) : MeasurableSet (S i) := by
    have hS : S i = (P.param i).target \
        ⋃ j : {j : Fin P.count // j < i}, (P.param j.val).target := by
      ext θ
      rw [hmem i θ]
      simp only [Set.mem_sdiff, Set.mem_iUnion]
      exact and_congr_right fun _ =>
        ⟨fun h ⟨j, hj⟩ => h j.val j.property hj,
          fun h j hj hθ => h ⟨⟨j, hj⟩, hθ⟩⟩
    rw [hS]
    exact (P.param i).open_target.measurableSet.diff
      (isOpen_iUnion fun j : {j : Fin P.count // j < i} =>
        (P.param j.val).open_target).measurableSet
  have hdisjoint : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro θ hi hj
    have hi' := (hmem i θ).mp hi
    have hj' := (hmem j θ).mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj'.2 i h hi'.1
    · exact hi'.2 j h hj'.1
  have hunion : (⋃ i, S i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro θ
    let T := Finset.univ.filter fun i : Fin P.count => θ ∈ (P.param i).target
    have hT : T.Nonempty := by
      obtain ⟨i, hi⟩ := P.covers θ
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := T.min' hT
    refine Set.mem_iUnion.mpr ⟨i, (hmem i θ).mpr ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp (T.min'_mem hT)).2
    · intro j hj hθ
      exact hj.not_ge (T.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩))
  have hpartition :
      (∫ θ, F θ ∂P.riemannianVolume) =
        ∑ i : Fin P.count, ∫ θ in S i, F θ ∂P.riemannianVolume := by
    rw [← integral_iUnion_fintype hmeas hdisjoint (fun _ => hF.integrableOn),
      hunion, setIntegral_univ]
  calc
    _ = ∑ i : Fin P.count, ∫ θ in S i, F θ ∂P.riemannianVolume := hpartition
    _ = _ := Finset.sum_congr rfl fun i _ =>
      P.setIntegral_riemannianVolume_param_image (P.measurableSet_integrationCell i)
        (fun _ hp => hp.1) F

/-- A scalar component of a chartwise smooth field is smooth in the link manifold. -/
private theorem hm_contMDiff_component (P : LinkAtlas 2 hmSphere)
    (W : hmSphere → Vec 3)
    (hW : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => W ((P.param i) p)) (P.param i).source)
    (a : Fin 3) :
    letI := P.chartedSpace
    ContMDiff (𝓘(ℝ, Vec 2)) 𝓘(ℝ) 2 (fun θ => W θ a) := by
  letI := P.chartedSpace
  intro θ
  obtain ⟨i, hi⟩ := P.covers θ
  let e := P.param i
  let proj : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj a
  have hchart : ContDiffOn ℝ 2 (fun q => W (e q) a) e.source :=
    proj.contDiff.comp_contDiffOn (hW i 2)
  have hp : e.symm θ ∈ e.source := e.map_target hi
  have hlocal :
      ContMDiffAt (𝓘(ℝ, Vec 2)) 𝓘(ℝ) 2 (fun q => W (e q) a) (e.symm θ) :=
    ((hchart (e.symm θ) hp).contDiffAt (e.open_source.mem_nhds hp)).contMDiffAt
  have hinv : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 2)) 2 e.symm θ :=
    (P.contMDiffAt_param_symm (i := i) hi).of_le (by simp)
  apply (hlocal.comp θ hinv).congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hi] with y hy
  change W y a = W (e (e.symm y)) a
  rw [e.right_inv hy]

/-- Coordinatewise integral symmetry implies symmetry of the finite ambient sum. -/
private theorem hm_integral_component_skew_eq_zero
    (μ : Measure hmSphere) (L R : Fin 3 → hmSphere → ℝ)
    (hL : ∀ a, Integrable (L a) μ) (hR : ∀ a, Integrable (R a) μ)
    (hGreen : ∀ a, (∫ θ, L a θ ∂μ) = ∫ θ, R a θ ∂μ) :
    (∫ θ, ((∑ a, L a θ) - ∑ a, R a θ) ∂μ) = 0 := by
  have hLi : Integrable (fun θ => ∑ a, L a θ) μ :=
    integrable_finsetSum Finset.univ (fun a _ => hL a)
  have hRi : Integrable (fun θ => ∑ a, R a θ) μ :=
    integrable_finsetSum Finset.univ (fun a _ => hR a)
  have hLsum : (∫ θ, ∑ a, L a θ ∂μ) = ∑ a, ∫ θ, L a θ ∂μ :=
    integral_finsetSum Finset.univ (fun a _ => hL a)
  have hRsum : (∫ θ, ∑ a, R a θ ∂μ) = ∑ a, ∫ θ, R a θ ∂μ :=
    integral_finsetSum Finset.univ (fun a _ => hR a)
  rw [integral_sub hLi hRi, hLsum, hRsum]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun a _ => hGreen a)

set_option maxHeartbeats 800000 in
/-- The integrated skew pairing of the traced second jets vanishes on the smooth tangent core. -/
theorem hm_represented_trace_skew_integral_eq_zero
    (P : LinkAtlas 2 hmSphere) {U V : hmSphere → Vec 3}
    (hU : ∀ θ : hmSphere, ⟪U θ, θ.val⟫_ℝ = 0)
    (hV : ∀ θ : hmSphere, ⟪V θ, θ.val⟫_ℝ = 0)
    (hUs : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun x => U ((P.param i) x)) (P.param i).source)
    (hVs : ∀ (i : Fin P.count) (m : ℕ),
      ContDiffOn ℝ m (fun x => V ((P.param i) x)) (P.param i).source)
    (u v : LinkJetL2 P 2)
    (hu : ∀ t : LinkJetIndex P 2, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (u t) x = hmWeightedJet P U t x)
    (hv : ∀ t : LinkJetIndex P 2, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (v t) x = hmWeightedJet P V t x) :
    (∑ i : Fin P.count, ∫ x : Vec 2,
      (⟪(hmJetComponent P u 0 (Nat.zero_le 2) i Fin.elim0) x,
        ∑ a : Fin 3, (hmJetComponent P v 2 le_rfl i (fun _ => a)) x⟫_ℝ -
       ⟪∑ a : Fin 3, (hmJetComponent P u 2 le_rfl i (fun _ => a)) x,
        (hmJetComponent P v 0 (Nat.zero_le 2) i Fin.elim0) x⟫_ℝ)) = 0 := by
  classical
  letI := P.chartedSpace
  letI := P.isManifold
  letI : CompactSpace hmSphere := isCompact_iff_compactSpace.mp P.compact_link
  letI : RiemannianBundle (fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ) :=
    ⟨P.inducedMetric.toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle P.inducedMetric
  letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec 2)) (n := ∞) (F := Vec 2)
    (V := fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ)
  letI : IsFiniteMeasure P.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere)
    infer_instance
  have hUc : ∀ a : Fin 3, ContMDiff (𝓘(ℝ, Vec 2)) 𝓘(ℝ) 2 (fun θ => U θ a) :=
    hm_contMDiff_component P U hUs
  have hVc : ∀ a : Fin 3, ContMDiff (𝓘(ℝ, Vec 2)) 𝓘(ℝ) 2 (fun θ => V θ a) :=
    hm_contMDiff_component P V hVs

  let lap (W : hmSphere → Vec 3) (θ : hmSphere) : Vec 3 :=
    WithLp.toLp 2 (fun a : Fin 3 => P.scalarLaplacian (fun z => W z a) θ)
  let F (θ : hmSphere) : ℝ := ⟪U θ, lap V θ⟫_ℝ - ⟪lap U θ, V θ⟫_ℝ
  have hlap (f : hmSphere → ℝ) (hf : ContMDiff (𝓘(ℝ, Vec 2)) 𝓘(ℝ) 2 f) :
      Continuous (P.scalarLaplacian f) := by
    change Continuous (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ, Vec 2)) f)
    exact TauCeti.Manifold.continuous_laplaceBeltrami hf
  have hleft (a : Fin 3) :
      Integrable (fun θ => U θ a * P.scalarLaplacian (fun z => V z a) θ)
        P.riemannianVolume :=
    ((hUc a).continuous.mul (hlap _ (hVc a))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hright (a : Fin 3) :
      Integrable (fun θ => P.scalarLaplacian (fun z => U z a) θ * V θ a)
        P.riemannianVolume :=
    ((hlap _ (hUc a)).mul (hVc a).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFsum : F = fun θ =>
      (∑ a : Fin 3, U θ a * P.scalarLaplacian (fun z => V z a) θ) -
        ∑ a : Fin 3, P.scalarLaplacian (fun z => U z a) θ * V θ a := by
    funext θ
    simp only [F, hm_inner_eq_sum_mul]
    rfl
  have hFi : Integrable F P.riemannianVolume := by
    rw [hFsum]
    exact (integrable_finsetSum Finset.univ (fun a _ => hleft a)).sub
      (integrable_finsetSum Finset.univ (fun a _ => hright a))

  have hcell (c : Fin P.count) (p : Vec 2) (hp : p ∈ P.integrationCell c) :
      let x : Vec 2 → hmSphere := P.param c
      let g := linkChartMetric x p
      let trace (W : hmSphere → Vec 3) :=
        ∑ I : Fin 2 → Fin 2, g⁻¹ (I 0) (I 1) • hmChartJet x W 2 p I
      ⟪U (x p), trace V⟫_ℝ - ⟪trace U, V (x p)⟫_ℝ = F (x p) := by
    intro x g trace
    let D (W : hmSphere → Vec 3) (i j : Fin 2) :=
      chartPartial i (fun q => chartPartial j (fun r => W (x r)) q) p -
        ∑ b : Fin 2, linkChristoffel x p i j b • chartPartial b (fun q => W (x q)) p
    let contract (W : hmSphere → Vec 3) :=
      ∑ i : Fin 2, ∑ j : Fin 2, g⁻¹ i j • D W i j
    have hcontract (W : hmSphere → Vec 3)
        (hW : ∀ (i : Fin P.count) (m : ℕ),
          ContDiffOn ℝ m (fun q => W ((P.param i) q)) (P.param i).source)
        (hWc : ∀ a : Fin 3,
          ContMDiff (𝓘(ℝ, Vec 2)) 𝓘(ℝ) 2 (fun θ => W θ a)) :
        contract W = lap W (x p) := by
      ext a
      let proj : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj a
      change proj (contract W) = P.scalarLaplacian (fun θ => W θ a) (x p)
      have hopen : IsOpen (P.param c).source := (P.param c).open_source
      have hp' : p ∈ (P.param c).source := hp.1
      have hd (b : Fin 2) :
          proj (chartPartial b (fun q => W (x q)) p) =
            chartPartial b (fun q => W (x q) a) p :=
        hm_chartPartial_coord
          (((hW c 2).differentiableOn (by decide) p hp').differentiableAt
            (hopen.mem_nhds hp')) b a
      have hd₂ (i j : Fin 2) :
          proj (chartPartial i (fun q => chartPartial j (fun r => W (x r)) q) p) =
            chartPartial i (fun q => chartPartial j (fun r => W (x r) a) q) p :=
        hm_chartPartial_chartPartial_coord hopen (hW c 2) hp' i j a
      simp only [contract, D, map_sum, map_sub, map_smul, smul_eq_mul, hd, hd₂]
      rw [P.scalarLaplacian_param (i := c) (hWc a) hp']
      let term : Fin 2 × Fin 2 → ℝ := fun ij =>
        g⁻¹ ij.1 ij.2 *
          (chartPartial ij.1 (chartPartial ij.2 (fun q => W (x q) a)) p -
            ∑ b : Fin 2, linkChristoffel x p ij.1 ij.2 b *
              chartPartial b (fun q => W (x q) a) p)
      change (∑ i : Fin 2, ∑ j : Fin 2, term (i, j)) =
        ∑ J : Fin 2 → Fin 2, term (J 0, J 1)
      calc
        _ = ∑ ij : Fin 2 × Fin 2, term ij := (Fintype.sum_prod_type term).symm
        _ = _ := Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)).symm term
          (fun J => term (J 0, J 1)) (fun ⟨i, j⟩ => rfl)
    have hpair :
        ⟪trace U, V (x p)⟫_ℝ - ⟪U (x p), trace V⟫_ℝ =
          ⟪contract U, V (x p)⟫_ℝ - ⟪U (x p), contract V⟫_ℝ :=
      hm_trace_skew_eq_ambient_contract P c p hp.1 U V hU hV (hUs c 2) (hVs c 2)
    have hamb :
        ⟪contract U, V (x p)⟫_ℝ - ⟪U (x p), contract V⟫_ℝ =
          ⟪lap U (x p), V (x p)⟫_ℝ - ⟪U (x p), lap V (x p)⟫_ℝ :=
      congrArg₂ (fun A B : Vec 3 => ⟪A, V (x p)⟫_ℝ - ⟪U (x p), B⟫_ℝ)
        (hcontract U hUs hUc) (hcontract V hVs hVc)
    simpa only [F, neg_sub] using congrArg (fun r : ℝ => -r) (hpair.trans hamb)

  let cellDensity (i : Fin P.count) : Vec 2 → ℝ :=
    (P.integrationCell i).indicator (fun p =>
      Real.sqrt (linkChartMetric (P.param i) p).det * F ((P.param i) p))
  have hvolume :
      (∑ i : Fin P.count, ∫ p : Vec 2, cellDensity i p) =
        ∫ θ, F θ ∂P.riemannianVolume := by
    have hrestrict (i : Fin P.count) :
        (∫ p : Vec 2, cellDensity i p) =
          ∫ p in P.integrationCell i,
            Real.sqrt (linkChartMetric (P.param i) p).det * F ((P.param i) p) :=
      integral_indicator (P.measurableSet_integrationCell i)
    calc
      _ = ∑ i : Fin P.count, ∫ p in P.integrationCell i,
          Real.sqrt (linkChartMetric (P.param i) p).det * F ((P.param i) p) :=
        Finset.sum_congr rfl fun i _ => hrestrict i
      _ = _ := (hm_integral_eq_sum_chart_cells P F hFi).symm
  let L (a : Fin 3) (θ : hmSphere) :=
    U θ a * P.scalarLaplacian (fun z => V z a) θ
  let R (a : Fin 3) (θ : hmSphere) :=
    P.scalarLaplacian (fun z => U z a) θ * V θ a
  have hGreen (a : Fin 3) :
      (∫ θ, L a θ ∂P.riemannianVolume) = ∫ θ, R a θ ∂P.riemannianVolume :=
    P.integral_mul_scalarLaplacian_eq (hUc a) (hVc a)
  have hFzero : (∫ θ, F θ ∂P.riemannianVolume) = 0 := by
    rw [hFsum]
    exact hm_integral_component_skew_eq_zero P.riemannianVolume L R hleft hright hGreen
  have hzero : (∑ i : Fin P.count, ∫ p : Vec 2, cellDensity i p) = 0 :=
    hvolume.trans hFzero
  refine Eq.trans ?_ hzero
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
  filter_upwards [hm_represented_trace_skew_ae_cell P U V u v hu hv i] with p hp
  rw [hp]
  by_cases hmem : p ∈ P.integrationCell i
  · simpa only [cellDensity, Set.indicator_of_mem hmem] using
      congrArg (fun r : ℝ => Real.sqrt (linkChartMetric (P.param i) p).det * r)
        (hcell i p hmem)
  · simp only [cellDensity, Set.indicator_of_notMem hmem]

end Schauder
