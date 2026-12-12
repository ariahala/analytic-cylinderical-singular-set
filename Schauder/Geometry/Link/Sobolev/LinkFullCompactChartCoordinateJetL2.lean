import Schauder.Geometry.Link.Sobolev.LinkAllOrderWeightedJetMemLp
import Schauder.Geometry.Link.Jets.LinkCompactChartJetFrameBound
import Schauder.Geometry.Link.Sobolev.LinkFirstFrameJetChartSourceL2

namespace Schauder

open MeasureTheory Bundle
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal

noncomputable section

private theorem continuousOn_compactJet_density {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) :
    ContinuousOn (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      (A.param i).source := by
  classical
  apply Real.continuous_sqrt.comp_continuousOn
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hdf : ContinuousAt (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
    ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).continuousAt_fderiv
      (by norm_num)
  have hv (b : Fin l) : ContinuousAt (linkChartVector x b) p := by
    change ContinuousAt (fun q =>
      fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single b 1)) p
    exact hdf.clm_apply continuousAt_const
  have hg (b c : Fin l) : ContinuousAt (fun q => g q b c) p :=
    (hv b).inner (hv c)
  have hprod (σ : Equiv.Perm (Fin l)) (S : Finset (Fin l)) :
      ContinuousAt (fun q => ∏ b ∈ S, g q (σ b) b) p := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuousAt_const
    | insert b S hb ih =>
      simp only [Finset.prod_insert hb]
      exact (hg (σ b) b).mul ih
  let term (σ : Equiv.Perm (Fin l)) (q : Vec l) : ℝ :=
    Equiv.Perm.sign σ • ∏ b : Fin l, g q (σ b) b
  have hterm (σ : Equiv.Perm (Fin l)) : ContinuousAt (term σ) p := by
    have hsign : ContinuousAt (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
      continuousAt_const
    apply (hsign.mul (hprod σ Finset.univ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q => by
      simp only [term, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
  have hsum (S : Finset (Equiv.Perm (Fin l))) :
      ContinuousAt (fun q => ∑ σ ∈ S, term σ q) p := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousAt_const
    | insert σ S hσ ih =>
      simp only [Finset.sum_insert hσ]
      exact (hterm σ).add ih
  change ContinuousAt (fun q => (g q).det) p
  simp only [Matrix.det_apply]
  exact hsum Finset.univ

private theorem integrableOn_compactJet_continuous {l : ℕ} {K : Set (Vec l)}
    (hK : IsCompact K) {f : Vec l → ℝ} (hf : ContinuousOn f K) :
    Integrable f ((volume : Measure (Vec l)).restrict K) := by
  let μ : Measure (Vec l) := volume
  letI : IsFiniteMeasure (μ.restrict K) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using
      (show μ K < ⊤ from hK.measure_lt_top)⟩
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hf.norm).bddAbove
  refine (integrable_const |M|).mono' (hf.aestronglyMeasurable hK.measurableSet) ?_
  filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with p hp
  exact (hM (Set.mem_image_of_mem _ hp)).trans (le_abs_self M)

/-- Integrate over the partition obtained by assigning each point to the first
chart whose target contains it. -/
private theorem integral_compactJet_cells {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (f : Γ → ℝ) (hf : Integrable f A.riemannianVolume) :
    (∫ θ, f θ ∂A.riemannianVolume) =
      ∑ i : Fin A.count, ∫ θ in (A.param i) '' A.integrationCell i,
        f θ ∂A.riemannianVolume := by
  classical
  let C (i : Fin A.count) := (A.param i) '' A.integrationCell i
  have hC (i : Fin A.count) (θ : Γ) :
      θ ∈ C i ↔ θ ∈ (A.param i).target ∧
        ∀ k : Fin A.count, k < i → θ ∉ (A.param k).target := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(A.param i).map_source hp.1, hp.2⟩
    · rintro ⟨hθ, hprev⟩
      have heq := (A.param i).right_inv hθ
      refine ⟨(A.param i).symm θ, ⟨(A.param i).map_target hθ, ?_⟩, heq⟩
      simpa only [heq] using hprev
  have hCm (i : Fin A.count) : MeasurableSet (C i) := by
    have heq : C i = (A.param i).target \
        ⋃ k : {k : Fin A.count // k < i}, (A.param k.val).target := by
      ext θ
      rw [hC]
      simp only [Set.mem_sdiff, Set.mem_iUnion]
      exact and_congr_right fun _ => ⟨fun h ⟨k, hk⟩ => h k.val k.property hk,
        fun h k hk hθ => h ⟨⟨k, hk⟩, hθ⟩⟩
    rw [heq]
    exact (A.param i).open_target.measurableSet.diff
      (isOpen_iUnion fun k : {k : Fin A.count // k < i} =>
        (A.param k.val).open_target).measurableSet
  have hcover : (⋃ i, C i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro θ
    let S := Finset.univ.filter fun i : Fin A.count => θ ∈ (A.param i).target
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := A.covers θ
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := S.min' hS
    refine Set.mem_iUnion.mpr ⟨i, (hC i θ).mpr ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp (S.min'_mem hS)).2
    · intro k hk hθ
      exact hk.not_ge (S.min'_le k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩))
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i k hik
    apply Set.disjoint_left.mpr
    intro θ hi hk
    have hi' := (hC i θ).mp hi
    have hk' := (hC k θ).mp hk
    rcases lt_or_gt_of_ne hik with h | h
    · exact hk'.2 i h hi'.1
    · exact hi'.2 k h hk'.1
  change (∫ θ, f θ ∂A.riemannianVolume) =
    ∑ i, ∫ θ in C i, f θ ∂A.riemannianVolume
  rw [← integral_iUnion_fintype hCm hdisj (fun _ => hf.integrableOn),
    hcover, setIntegral_univ]

set_option maxHeartbeats 800000 in
/-- A single frame component on the full compact chart piece is controlled by
its weighted representatives on the disjoint cells. -/
private theorem compactJet_frame_energy {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : Fin (s + 1)) (i : Fin A.count) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) (m : ℝ)
    (hmK : ∀ p ∈ K, m ≤ Real.sqrt (linkChartMetric (A.param i) p).det)
    (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p)
    (a : Fin k.val → Fin d) :
    Integrable (fun p => ‖linkFrameJet (A.param i) u.val k.val a p‖ ^ 2)
      ((volume : Measure (Vec l)).restrict K) ∧
    m * (∫ p in K, ‖linkFrameJet (A.param i) u.val k.val a p‖ ^ 2) ≤
      ∑ b : Fin A.count, ‖v (⟨k, b, a⟩ : LinkJetIndex A s)‖ ^ 2 := by
  classical
  obtain ⟨F, hFcont, hF⟩ := A.exists_continuous_linkFrameJet_all_orders hsphere u k.val a
  let x := A.param i
  let f (θ : Γ) : ℝ := ‖F θ‖ ^ 2
  let D (p : Vec l) : ℝ := Real.sqrt (linkChartMetric x p).det
  let g (p : Vec l) : ℝ := ‖linkFrameJet x u.val k.val a p‖ ^ 2
  let μ : Measure (Vec l) := volume
  have hf : Continuous f := hFcont.norm.pow 2
  have hf₀ (θ : Γ) : 0 ≤ f θ := sq_nonneg _
  have hx : ContinuousOn x x.source := fun p hp => (x.continuousAt hp).continuousWithinAt
  have hfx : ContinuousOn (fun p => f (x p)) K := (hf.comp_continuousOn hx).mono hKi
  have hgK (p : Vec l) (hp : p ∈ K) : f (x p) = g p := by
    simp only [f, g, x, hF i p (hKi hp)]
  have hg : ContinuousOn g K := by
    apply hfx.congr
    intro p hp
    exact (hgK p hp).symm
  have hgi : Integrable g (μ.restrict K) := integrableOn_compactJet_continuous hK hg
  have hD : ContinuousOn D K := (continuousOn_compactJet_density A i).mono hKi
  have hDi : Integrable (fun p => D p * f (x p)) (μ.restrict K) :=
    integrableOn_compactJet_continuous hK (hD.mul hfx)
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  letI := A.chartedSpace
  letI := A.isManifold
  letI : Bundle.RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  letI : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  have hfi : Integrable f A.riemannianVolume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hcell (b : Fin A.count) :
      ‖v (⟨k, b, a⟩ : LinkJetIndex A s)‖ ^ 2 =
        ∫ θ in (A.param b) '' A.integrationCell b, f θ ∂A.riemannianVolume := by
    let t : LinkJetIndex A s := ⟨k, b, a⟩
    change ‖v t‖ ^ 2 = _
    have hS := A.measurableSet_integrationCell b
    rw [A.setIntegral_riemannianVolume_param_image hS (fun _ hp => hp.1)]
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    have heq : (fun p => ‖(v t) p‖ ^ 2) =ᵐ[volume]
        (A.integrationCell b).indicator (fun p =>
          Real.sqrt (linkChartMetric (A.param b) p).det * f ((A.param b) p)) := by
      filter_upwards [hv t] with p hp
      rw [hp]
      change ‖(A.integrationCell b).indicator (fun q =>
        Real.sqrt (Real.sqrt (linkChartMetric (A.param b) q).det) •
          linkFrameJet (A.param b) u.val k.val a q) p‖ ^ 2 = _
      by_cases hmem : p ∈ A.integrationCell b
      · simp only [Set.indicator_of_mem hmem, ← hF b p hmem.1, norm_smul,
          Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
          Real.sq_sqrt (Real.sqrt_nonneg _), f]
      · simp only [Set.indicator_of_notMem hmem, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact (integral_congr_ae heq).trans (integral_indicator hS)
  refine ⟨hgi, ?_⟩
  change m * (∫ p in K, g p ∂μ) ≤ _
  calc
    m * (∫ p in K, g p ∂μ) = ∫ p in K, m * g p ∂μ := by
      rw [integral_const_mul]
    _ ≤ ∫ p in K, D p * f (x p) ∂μ := by
      refine integral_mono_ae (hgi.const_mul m) hDi ?_
      filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with p hp
      rw [← hgK p hp]
      exact mul_le_mul_of_nonneg_right (hmK p hp) (hf₀ (x p))
    _ = ∫ θ in x '' K, f θ ∂A.riemannianVolume :=
      (A.setIntegral_riemannianVolume_param_image (i := i) hK.measurableSet hKi f).symm
    _ ≤ ∫ θ, f θ ∂A.riemannianVolume := by
      calc
        _ ≤ ∫ θ in Set.univ, f θ ∂A.riemannianVolume :=
          setIntegral_mono_set hfi.integrableOn (Filter.Eventually.of_forall hf₀)
            (Filter.Eventually.of_forall (Set.subset_univ (x '' K)))
        _ = _ := setIntegral_univ
    _ = _ := (integral_compactJet_cells A f hfi).trans
      (Finset.sum_congr rfl fun b _ => (hcell b).symm)

set_option maxHeartbeats 800000 in
/-- The global weighted jet controls a smooth coordinate component on the entire
compact chart piece, including points assigned to other integration cells. -/
theorem LinkAtlas.exists_eLpNorm_linkChartJet_le_on_compact
    {l d s j : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hj : j ≤ s)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKi : K ⊆ (A.param i).source) (I : Fin j → Fin l) :
    ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (v : LinkJetL2 A s),
      (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v t) p = weightedJetComponent A u t p) →
      eLpNorm (fun p => linkChartJet (A.param i) u.val j p I) 2
          ((volume : Measure (Vec l)).restrict K) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  classical
  by_cases hK₀ : K = ∅
  · subst K
    exact ⟨0, fun _ _ _ => by simp⟩
  have hne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK₀
  let D (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
  have hD : ContinuousOn D K := (continuousOn_compactJet_density A i).mono hKi
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hD
  let m := D p₀
  have hm : 0 < m := Real.sqrt_pos.mpr (A.posDef_chartMetric (hKi hp₀)).det_pos
  have hmK (p : Vec l) (hp : p ∈ K) : m ≤ D p := hmin hp
  obtain ⟨B, hB, hbound⟩ :=
    A.exists_norm_linkChartJet_le_frameNorm_on_compact i j K hK hKi
  let C : ℝ≥0 := ⟨Real.sqrt (B ^ 2 / m), Real.sqrt_nonneg _⟩
  refine ⟨C, ?_⟩
  intro u v hv
  let k : Fin (s + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let μ : Measure (Vec l) := volume
  let Q (p : Vec l) := linkChartJet (A.param i) u.val j p I
  let G (a : Fin j → Fin d) (p : Vec l) :=
    ‖linkFrameJet (A.param i) u.val j a p‖ ^ 2
  let t (b : (Fin j → Fin d) × Fin A.count) : LinkJetIndex A s := ⟨k, b.2, b.1⟩
  have hframe (a : Fin j → Fin d) :
      Integrable (G a) (μ.restrict K) ∧
        m * (∫ p in K, G a p ∂μ) ≤ ∑ b : Fin A.count, ‖v (t (a, b))‖ ^ 2 :=
    compactJet_frame_energy A hsphere k i K hK hKi m hmK u v hv a
  have ht : Function.Injective t := by
    intro b c h
    have he : (⟨k, (b.2, b.1)⟩ : LinkJetIndex A s) = ⟨k, (c.2, c.1)⟩ := h
    have hp : (b.2, b.1) = (c.2, c.1) := by
      first
      | exact Sigma.mk.inj he
      | exact eq_of_heq (Sigma.mk.inj_iff.mp he).2
      | simpa only [Sigma.mk.injEq, heq_eq_eq, true_and] using he
      | injection he <;> assumption
    exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)
  let E (q : LinkJetIndex A s) := ‖v q‖ ^ 2
  have hnorm : ‖v‖ ^ 2 = ∑ q, E q := PiLp.norm_sq_eq_of_L2 _ v
  have hsum : (∑ a : Fin j → Fin d, ∫ p in K, G a p ∂μ) ≤ ‖v‖ ^ 2 / m := by
    apply (le_div_iff₀ hm).2
    rw [mul_comm _ m, Finset.mul_sum]
    calc
      (∑ a : Fin j → Fin d, m * (∫ p in K, G a p ∂μ)) ≤
          ∑ a : Fin j → Fin d, ∑ b : Fin A.count, E (t (a, b)) :=
        Finset.sum_le_sum fun a _ => (hframe a).2
      _ = ∑ b : (Fin j → Fin d) × Fin A.count, E (t b) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ q ∈ Finset.univ.image t, E q :=
        (Finset.sum_image (fun b _ c _ h => ht h)).symm
      _ ≤ ∑ q, E q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun q _ _ => sq_nonneg ‖v q‖)
      _ = ‖v‖ ^ 2 := hnorm.symm
  have hQi : Integrable (fun p => ‖Q p‖ ^ 2) (μ.restrict K) :=
    integrableOn_compactJet_continuous hK
      (((A.contDiffOn_linkChartJet hsphere u i j I 0).continuousOn.mono hKi).norm.pow 2)
  have hGi : Integrable (fun p => ∑ a : Fin j → Fin d, G a p) (μ.restrict K) := by
    first
    | exact integrable_finset_sum Finset.univ (fun a _ => (hframe a).1)
    | exact integrable_finsetSum Finset.univ (fun a _ => (hframe a).1)
  have hGintegral :
      (∫ p in K, ∑ a : Fin j → Fin d, G a p ∂μ) =
        ∑ a : Fin j → Fin d, ∫ p in K, G a p ∂μ := by
    first
    | exact integral_finset_sum Finset.univ (fun a _ => (hframe a).1)
    | exact integral_finsetSum Finset.univ (fun a _ => (hframe a).1)
  have henergy : (∫ p in K, ‖Q p‖ ^ 2 ∂μ) ≤ ((C : ℝ) * ‖v‖) ^ 2 := by
    calc
      (∫ p in K, ‖Q p‖ ^ 2 ∂μ) ≤
          ∫ p in K, B ^ 2 * (∑ a : Fin j → Fin d, G a p) ∂μ := by
        refine integral_mono_ae hQi (hGi.const_mul (B ^ 2)) ?_
        filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with p hp
        have hle : ‖Q p‖ ≤ B * Real.sqrt (∑ a : Fin j → Fin d, G a p) :=
          hbound u p hp I
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg
          ‖linkFrameJet (A.param i) u.val j a p‖)] at hsq
      _ = B ^ 2 * (∑ a : Fin j → Fin d, ∫ p in K, G a p ∂μ) := by
        rw [integral_const_mul, hGintegral]
      _ ≤ B ^ 2 * (‖v‖ ^ 2 / m) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = ((C : ℝ) * ‖v‖) ^ 2 := by
        change _ = (Real.sqrt (B ^ 2 / m) * ‖v‖) ^ 2
        rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg _) hm.le)]
        simp only [div_eq_mul_inv]
        ring
  change eLpNorm Q 2 (μ.restrict K) ≤ _
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpow (p : Vec l) : ‖Q p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖Q p‖ ^ 2) := by
    have hn : ENNReal.ofReal ‖Q p‖ = ‖Q p‖ₑ := by
      first
      | exact ofReal_norm _
      | exact ENNReal.ofReal_norm _
      | rw [enorm_eq_nnnorm, ← coe_nnnorm, ENNReal.ofReal_coe_nnreal]
    calc
      ‖Q p‖ₑ ^ (2 : ℝ) = ‖Q p‖ₑ ^ (2 : ℕ) := ENNReal.rpow_natCast _ _
      _ = ENNReal.ofReal (‖Q p‖ ^ 2) := by
        rw [pow_two, pow_two, ENNReal.ofReal_mul (norm_nonneg _), hn]
  have h₂₀ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h₂_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hQcont : ContinuousOn Q K :=
    (A.contDiffOn_linkChartJet hsphere u i j I 0).continuousOn.mono hKi
  have hQ : AEStronglyMeasurable Q (μ.restrict K) :=
    hQcont.aestronglyMeasurable hK.measurableSet
  rw [eLpNorm_eq_eLpNorm' h₂₀ h₂_top hQ]
  change (∫⁻ p, ‖Q p‖ₑ ^ (2 : ℝ≥0∞).toReal ∂(μ.restrict K)) ^
    (1 / (2 : ℝ≥0∞).toReal) ≤ _
  rw [htwo]
  simp_rw [hpow]
  rw [← ofReal_integral_eq_lintegral_ofReal hQi
    (Filter.Eventually.of_forall fun p => sq_nonneg ‖Q p‖)]
  have hproduct : ENNReal.ofReal ((C : ℝ) * ‖v‖) =
      (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
    calc
      ENNReal.ofReal ((C : ℝ) * ‖v‖) =
          ENNReal.ofReal (C : ℝ) * ENNReal.ofReal ‖v‖ :=
        ENNReal.ofReal_mul C.coe_nonneg
      _ = (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
        rw [ENNReal.ofReal_coe_nnreal]
  calc
    _ ≤ (ENNReal.ofReal (((C : ℝ) * ‖v‖) ^ 2)) ^ (1 / (2 : ℝ)) :=
      ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal henergy) (by norm_num)
    _ = (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
      let r : ℝ := (C : ℝ) * ‖v‖
      have hr : 0 ≤ r := mul_nonneg C.property (norm_nonneg _)
      have hsqrt : (r ^ 2) ^ (1 / (2 : ℝ)) = r := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hr]
      calc
        (ENNReal.ofReal (r ^ 2)) ^ (1 / (2 : ℝ)) =
            ENNReal.ofReal ((r ^ 2) ^ (1 / (2 : ℝ))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num)]
        _ = ENNReal.ofReal r := congrArg ENNReal.ofReal hsqrt
        _ = (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := hproduct

end

end Schauder
