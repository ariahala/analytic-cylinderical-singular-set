import Schauder.Geometry.Link.Sobolev.LinkCompactCoordinateJetDerivativeL2
import Schauder.Geometry.Link.Sobolev.LinkFullChartCoordinateJetCLM
import Schauder.Geometry.Link.Sobolev.LinkSphericalSmoothJetsSpan

namespace Schauder

open MeasureTheory
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

private theorem compactJet_eLpNorm_sum_le {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (S : Finset ι) (q : ι → α → E)
    (c : ι → ℝ≥0) (V : ℝ≥0∞)
    (hm : ∀ a ∈ S, AEStronglyMeasurable (q a) μ)
    (hb : ∀ a ∈ S, eLpNorm (q a) 2 μ ≤ (c a : ℝ≥0∞) * V) :
    AEStronglyMeasurable (fun p => ∑ a ∈ S, ‖q a p‖) μ ∧
      eLpNorm (fun p => ∑ a ∈ S, ‖q a p‖) 2 μ ≤
        ((∑ a ∈ S, c a : ℝ≥0) : ℝ≥0∞) * V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, ENNReal.coe_zero, zero_mul]
    constructor
    · exact aestronglyMeasurable_const
    · change eLpNorm (0 : α → ℝ) 2 μ ≤ 0
      simp
  | insert a S ha ih =>
    have hma := hm a (Finset.mem_insert_self a S)
    have hba := hb a (Finset.mem_insert_self a S)
    obtain ⟨hms, hbs⟩ := ih
      (fun b hb => hm b (Finset.mem_insert_of_mem hb))
      (fun b hb' => hb b (Finset.mem_insert_of_mem hb'))
    let f : α → ℝ := fun p => ‖q a p‖
    let g : α → ℝ := fun p => ∑ b ∈ S, ‖q b p‖
    have hf : AEStronglyMeasurable f μ := hma.norm
    have hfbound : eLpNorm f 2 μ ≤ (c a : ℝ≥0∞) * V := by
      dsimp only [f]
      rw [eLpNorm_norm] <;> first | exact hba | exact hma
    simp only [Finset.sum_insert ha, ENNReal.coe_add, add_mul]
    refine ⟨hf.add hms, ?_⟩
    change eLpNorm (f + g) 2 μ ≤ _
    calc
      eLpNorm (f + g) 2 μ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
        apply eLpNorm_add_le <;> first | exact hf | exact hms | norm_num
      _ ≤ _ := add_le_add hfbound hbs

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem LinkAtlas.exists_compactCoordinateJetDerivativeCLM
    {l d s j : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hj : j + 1 ≤ s)
    (i : Fin A.count) (I : Fin j → Fin l) (K : Set (Vec l))
    (hK : IsCompact K) (hsource : K ⊆ (A.param i).source) :
    ∃ D : LinkSobolev A s →L[ℝ]
        Lp (Vec l →L[ℝ] Vec d) 2 ((volume : Measure (Vec l)).restrict K),
      ∀ (v : LinkSobolev A s) (u : SmoothNormalSection A),
        (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
          (v.val t) p = weightedJetComponent A u t p) →
        ∀ᵐ p ∂((volume : Measure (Vec l)).restrict K),
          (D v) p = fderiv ℝ (fun q => linkChartJet (A.param i) u.val j q I) p := by
  classical
  let V := LinkJetL2 A s
  let μ := (volume : Measure (Vec l)).restrict K
  let W := Lp (Vec l →L[ℝ] Vec d) 2 μ
  letI : CompleteSpace W := by
    change CompleteSpace (Lp (Vec l →L[ℝ] Vec d) 2 μ)
    infer_instance
  let U := (A.param i).source
  have hU : IsOpen U := (A.param i).open_source
  let Rep (x : V) (u : SmoothNormalSection A) : Prop :=
    ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (x t) p = weightedJetComponent A u t p
  let Q (u : SmoothNormalSection A) (n : ℕ) (J : Fin n → Fin l) (p : Vec l) :=
    linkChartJet (A.param i) u.val n p J
  let R (u : SmoothNormalSection A) (p : Vec l) := fderiv ℝ (Q u j I) p
  have hRm (u : SmoothNormalSection A) : AEStronglyMeasurable (R u) μ := by
    refine (show ContinuousOn (R u) K from ?_).aestronglyMeasurable hK.measurableSet
    intro p hp
    exact (((A.contDiffOn_linkChartJet hsphere u i j I 1).contDiffAt
      (hU.mem_nhds (hsource hp))).continuousAt_fderiv
        (by norm_num)).continuousWithinAt

  obtain ⟨C, hC⟩ :=
    A.exists_eLpNorm_fderiv_linkChartJet_le_on_compact hsphere i K hK hsource j
  have hbound (x : V) (u : SmoothNormalSection A) (hu : Rep x u) :
      eLpNorm (R u) 2 μ ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖x‖ := by
    let y : LinkJetL2 A (j + 1) := restrictLinkJetCLM A hj x
    have hy : ∀ t : LinkJetIndex A (j + 1), ∀ᵐ p ∂(volume : Measure (Vec l)),
        (y t) p = weightedJetComponent A u t p := by
      intro t
      change ∀ᵐ p ∂(volume : Measure (Vec l)),
        (restrictLinkJetCLM A hj x t) p = weightedJetComponent A u t p
      filter_upwards [hu ⟨⟨t.1.val,
        Nat.lt_succ_of_le ((Nat.le_of_lt_succ t.1.isLt).trans hj)⟩, t.2⟩] with p hp
      rw [restrictLinkJetCLM_apply]
      exact hp
    have hymem : y ∈ smoothLinkJets A (j + 1) := ⟨u, hy⟩
    let w : LinkSobolev A (j + 1) := ⟨y, by
      first
      | exact subset_closure hymem
      | exact subset_closure (Submodule.subset_span hymem)
      | change y ∈ closure (↑(Submodule.span ℝ (smoothLinkJets A (j + 1))) : Set _)
        rw [span_smoothLinkJets_eq A hsphere (j + 1)]
        exact subset_closure hymem⟩
    have hw : ‖w‖ ≤ ‖x‖ := norm_restrictLinkJetCLM_apply_le A hj x
    have hw' : ENNReal.ofReal ‖w‖ ≤ ENNReal.ofReal ‖x‖ :=
      ENNReal.ofReal_le_ofReal hw
    refine (hC u w hy I).trans ?_
    gcongr <;> exact hw'
  have hmem (x : V) (u : SmoothNormalSection A) (hu : Rep x u) :
      MemLp (R u) 2 μ := by
    have hfinite : (C : ℝ≥0∞) * ENNReal.ofReal ‖x‖ ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    exact (hbound x u hu).trans_lt (lt_top_iff_ne_top.mpr hfinite)
  let cls (x : V) (u : SmoothNormalSection A) (hu : Rep x u) : W :=
    (hmem x u hu).toLp (R u)
  have hcls (x : V) (u : SmoothNormalSection A) (hu : Rep x u) :
      ∀ᵐ p ∂μ, (cls x u hu) p = R u p :=
    MemLp.coeFn_toLp (hmem x u hu)
  have hnorm_of_bound (x : V) (u : SmoothNormalSection A) (hu : Rep x u) (B : ℝ≥0)
      (hb : eLpNorm (R u) 2 μ ≤ (B : ℝ≥0∞) * ENNReal.ofReal ‖x‖) :
      ‖cls x u hu‖ ≤ (B : ℝ) * ‖x‖ := by
    rw [Lp.norm_def, eLpNorm_congr_ae (hcls x u hu)]
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) hb
    simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal (norm_nonneg x)] using h

  let combine (a b : ℝ) (u v : SmoothNormalSection A) : SmoothNormalSection A := by
    refine ⟨fun θ => a • u.val θ + b • v.val θ, ?_⟩
    intro m n
    exact ((u.property m n).const_smul a).add ((v.property m n).const_smul b)
  have hrep (a b : ℝ) (x y : V) (u v : SmoothNormalSection A)
      (hu : Rep x u) (hv : Rep y v) : Rep (a • x + b • y) (combine a b u v) := by
    intro t
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    filter_upwards [Lp.coeFn_add (a • x t) (b • y t), Lp.coeFn_smul a (x t),
      Lp.coeFn_smul b (y t), hu t, hv t] with p hadd ha hb hpu hpv
    simp only [Pi.add_apply] at hadd
    simp only [Pi.smul_apply] at ha hb
    rw [hadd, ha, hb, hpu, hpv]
    exact (weightedJetComponent_linear_combination A hsphere u v (combine a b u v)
      a b (fun _ => rfl) t p).symm
  have hRlinear (a b : ℝ) (u v : SmoothNormalSection A) :
      ∀ᵐ p ∂μ, R (combine a b u v) p = a • R u p + b • R v p := by
    have hd (z : SmoothNormalSection A) (n : ℕ) (J : Fin n → Fin l) :
        DifferentiableOn ℝ (Q z n J) U :=
      (A.contDiffOn_linkChartJet hsphere z i n J 1).differentiableOn one_ne_zero
    have hjet (n : ℕ) : ∀ p ∈ U, ∀ J : Fin n → Fin l,
        Q (combine a b u v) n J p = a • Q u n J p + b • Q v n J p := by
      induction n with
      | zero =>
        intro p _ J
        simp only [Q, linkChartJet, combine, Submodule.coe_add, Submodule.coe_smul]
      | succ n ih =>
        exact linkChartJet_succ_linear_combination (A.param i) u.val v.val
          (combine a b u v).val a b hU (hd u n) (hd v n) ih
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l))) hK.measurableSet]
      with p hp
    have hpU : p ∈ U := hsource hp
    have hpu : HasFDerivAt (Q u j I) (R u p) p :=
      ((hd u j I p hpU).differentiableAt (hU.mem_nhds hpU)).hasFDerivAt
    have hpv : HasFDerivAt (Q v j I) (R v p) p :=
      ((hd v j I p hpU).differentiableAt (hU.mem_nhds hpU)).hasFDerivAt
    have heq : Q (combine a b u v) j I =ᶠ[𝓝 p]
        (fun q => a • Q u j I q + b • Q v j I q) := by
      filter_upwards [hU.mem_nhds hpU] with q hq
      exact hjet j q hq I
    have hsum : HasFDerivAt (fun q => a • Q u j I q + b • Q v j I q)
        (a • R u p + b • R v p) p :=
      (hpu.const_smul a).add (hpv.const_smul b)
    first
    | exact (hsum.congr_of_eventuallyEq heq).fderiv
    | exact (hsum.congr_of_eventuallyEq heq.symm).fderiv
  have hlinear (a b : ℝ) (x y : V) (u v : SmoothNormalSection A)
      (hu : Rep x u) (hv : Rep y v) :
      cls (a • x + b • y) (combine a b u v) (hrep a b x y u v hu hv) =
        a • cls x u hu + b • cls y v hv := by
    apply Lp.ext
    filter_upwards [hcls _ _ (hrep a b x y u v hu hv), hRlinear a b u v,
      Lp.coeFn_add (a • cls x u hu) (b • cls y v hv),
      Lp.coeFn_smul a (cls x u hu), Lp.coeFn_smul b (cls y v hv),
      hcls x u hu, hcls y v hv] with p hcomb hderiv hadd ha hb hpu hpv
    simp only [Pi.add_apply] at hadd
    simp only [Pi.smul_apply] at ha hb
    rw [hcomb, hderiv, hadd, ha, hb, hpu, hpv]
  have hindep (x : V) (u v : SmoothNormalSection A) (hu : Rep x u) (hv : Rep x v) :
      cls x u hu = cls x v hv := by
    let z := cls ((1 : ℝ) • x + (-1 : ℝ) • x) (combine 1 (-1) u v)
      (hrep 1 (-1) x x u v hu hv)
    have hzle : ‖z‖ ≤ 0 := by
      have hdiffRep := hrep 1 (-1) x x u v hu hv
      have h := hnorm_of_bound _ _ hdiffRep C (hbound _ _ hdiffRep)
      simpa only [one_smul, neg_smul, add_neg_cancel, norm_zero, mul_zero] using h
    have hz : z = 0 := norm_eq_zero.mp (le_antisymm hzle (norm_nonneg z))
    have hdiff : z = cls x u hu - cls x v hv := by
      simpa only [one_smul, neg_smul, sub_eq_add_neg] using hlinear 1 (-1) x x u v hu hv
    exact sub_eq_zero.mp (hdiff.symm.trans hz)

  choose T₀ hT₀ using fun J : Fin j → Fin l =>
    A.exists_fullChartCoordinateJetCLM hsphere ((Nat.le_succ j).trans hj)
      i J K hK hsource
  choose T₁ hT₁ using fun J : Fin (j + 1) → Fin l =>
    A.exists_fullChartCoordinateJetCLM hsphere hj i J K hK hsource
  obtain ⟨B₀, hB₀, hpoint⟩ :=
    A.exists_norm_fderiv_linkChartJet_le_on_compact hsphere i j hK hsource
  let B : ℝ≥0 := ⟨B₀, hB₀⟩
  let C₀ : ℝ≥0 := ∑ J, ‖T₀ J‖₊
  let C₁ : ℝ≥0 := ∑ J, ‖T₁ J‖₊
  have hcomponent (v : LinkSobolev A s) (u : SmoothNormalSection A)
      (n : ℕ) (J : Fin n → Fin l) (T : LinkSobolev A s →L[ℝ] Lp (Vec d) 2 μ)
      (hT : ∀ᵐ p ∂μ, (T v) p = Q u n J p) :
      eLpNorm (Q u n J) 2 μ ≤ (‖T‖₊ : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
    have hfinite : eLpNorm (T v) 2 μ ≠ ⊤ := by
      first
      | exact Lp.eLpNorm_ne_top (T v)
      | exact (Lp.memLp (T v)).2.ne
      | exact (Lp.memLp (T v)).2
    calc
      eLpNorm (Q u n J) 2 μ = ENNReal.ofReal ‖T v‖ := by
        rw [← eLpNorm_congr_ae hT, Lp.norm_def, ENNReal.ofReal_toReal hfinite]
      _ ≤ ENNReal.ofReal (‖T‖ * ‖v‖) := ENNReal.ofReal_le_ofReal (T.le_opNorm v)
      _ = _ := by
        rw [ENNReal.ofReal_mul (norm_nonneg T)]
        change ENNReal.ofReal (‖T‖₊ : ℝ) * ENNReal.ofReal ‖v‖ = _
        rw [ENNReal.ofReal_coe_nnreal]
  have hchartBound (v : LinkSobolev A s) (u : SmoothNormalSection A) (hv : Rep v.val u) :
      eLpNorm (R u) 2 μ ≤ ((B * (C₀ + C₁) : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
    let G (n : ℕ) (p : Vec l) : ℝ := ∑ J : Fin n → Fin l, ‖Q u n J p‖
    let g : Vec l → ℝ := G j + G (j + 1)
    let N : ℝ≥0∞ := ENNReal.ofReal ‖v‖
    have hm (n : ℕ) (J : Fin n → Fin l) : AEStronglyMeasurable (Q u n J) μ :=
      ((A.contDiffOn_linkChartJet hsphere u i n J 0).continuousOn.mono
        hsource).aestronglyMeasurable hK.measurableSet
    obtain ⟨hm₀, hb₀⟩ := compactJet_eLpNorm_sum_le Finset.univ (Q u j)
      (fun J => ‖T₀ J‖₊) N (fun J _ => hm j J)
      (fun J _ => hcomponent v u j J (T₀ J) (hT₀ J v u hv))
    obtain ⟨hm₁, hb₁⟩ := compactJet_eLpNorm_sum_le Finset.univ (Q u (j + 1))
      (fun J => ‖T₁ J‖₊) N (fun J _ => hm (j + 1) J)
      (fun J _ => hcomponent v u (j + 1) J (T₁ J) (hT₁ J v u hv))
    have hgm : AEStronglyMeasurable g μ := hm₀.add hm₁
    have hgb : eLpNorm g 2 μ ≤ ((C₀ : ℝ≥0∞) + (C₁ : ℝ≥0∞)) * N := by
      calc
        eLpNorm g 2 μ ≤ eLpNorm (G j) 2 μ + eLpNorm (G (j + 1)) 2 μ := by
          change eLpNorm (G j + G (j + 1)) 2 μ ≤ _
          apply eLpNorm_add_le <;> first | exact hm₀ | exact hm₁ | norm_num
        _ ≤ (C₀ : ℝ≥0∞) * N + (C₁ : ℝ≥0∞) * N := add_le_add hb₀ hb₁
        _ = _ := (add_mul _ _ _).symm
    have hBm : AEStronglyMeasurable (fun p => (B : ℝ) * g p) μ :=
      (aestronglyMeasurable_const :
        AEStronglyMeasurable (fun _ : Vec l => (B : ℝ)) μ).mul hgm
    have hmono : ∀ᵐ p ∂μ, ‖R u p‖ ≤ ‖(B : ℝ) * g p‖ := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l)))
        hK.measurableSet] with p hp
      have hp' : ‖R u p‖ ≤ (B : ℝ) * g p := hpoint u p hp I
      rw [Real.norm_eq_abs]
      exact hp'.trans (le_abs_self _)
    have hmonoₑ : ∀ᵐ p ∂μ, ‖R u p‖ₑ ≤ ‖(B : ℝ) * g p‖ₑ := by
      filter_upwards [hmono] with p hp
      simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hp
    have hscale : eLpNorm (fun p => (B : ℝ) * g p) 2 μ ≤
        (B : ℝ≥0∞) * eLpNorm g 2 μ := by
      have hB : ‖(B : ℝ)‖ₑ = (B : ℝ≥0∞) := by
        rw [← ofReal_norm, Real.norm_of_nonneg B.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [← hB]
      change eLpNorm ((B : ℝ) • g) 2 μ ≤ _
      exact eLpNorm_const_smul_le
    calc
      eLpNorm (R u) 2 μ ≤ eLpNorm (fun p => (B : ℝ) * g p) 2 μ := by
        apply eLpNorm_mono_ae <;>
          first | exact hRm u | exact hBm | exact hmono | exact hmonoₑ
      _ ≤ (B : ℝ≥0∞) * eLpNorm g 2 μ := hscale
      _ ≤ (B : ℝ≥0∞) * (((C₀ : ℝ≥0∞) + (C₁ : ℝ≥0∞)) * N) := by
        gcongr <;> exact hgb
      _ = _ := by rw [ENNReal.coe_mul, ENNReal.coe_add, mul_assoc]

  let S : Submodule ℝ V := Submodule.span ℝ (smoothLinkJets A s)
  have hspan : (S : Set V) = smoothLinkJets A s := span_smoothLinkJets_eq A hsphere s
  have hsmooth (x : S) : ∃ u : SmoothNormalSection A, Rep x.val u := by
    have hx : x.val ∈ (S : Set V) := x.property
    rw [hspan] at hx
    exact hx
  let u₀ (x : S) := Classical.choose (hsmooth x)
  have hu₀ (x : S) : Rep x.val (u₀ x) := Classical.choose_spec (hsmooth x)
  let f (x : S) : W := cls x.val (u₀ x) (hu₀ x)
  have hf (x : S) (u : SmoothNormalSection A) (hu : Rep x.val u) :
      f x = cls x.val u hu :=
    hindep x.val (u₀ x) u (hu₀ x) hu
  have hflinear (a b : ℝ) (x y : S) :
      f (a • x + b • y) = a • f x + b • f y :=
    (hf (a • x + b • y) (combine a b (u₀ x) (u₀ y))
      (hrep a b x.val y.val (u₀ x) (u₀ y) (hu₀ x) (hu₀ y))).trans
      (hlinear a b x.val y.val (u₀ x) (u₀ y) (hu₀ x) (hu₀ y))
  let F₀ : S →ₗ[ℝ] W :=
    { toFun := f
      map_add' := fun x y => by simpa only [one_smul] using hflinear 1 1 x y
      map_smul' := fun a x => by
        change f (a • x) = a • f x
        simpa only [zero_smul, add_zero] using hflinear a 0 x x }

  let e₀ : S →ₗ[ℝ] LinkSobolev A s :=
    { toFun := fun x => ⟨x.val, by
        have hx : x.val ∈ closure (S : Set V) := subset_closure x.property
        first
        | exact hx
        | simpa only [hspan] using hx⟩
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
  let e : S →L[ℝ] LinkSobolev A s := e₀.mkContinuous 1 (fun x => by
    change ‖x‖ ≤ 1 * ‖x‖
    rw [one_mul])
  have he : Isometry e := fun _ _ => rfl
  have hdense : DenseRange e := by
    intro v
    have hv : v.val ∈ closure (S : Set V) := by
      first
      | exact v.property
      | rw [hspan]
        exact v.property
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.mp hv ε hε
    refine ⟨e ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, ?_⟩
    first
    | exact hdist
    | exact (dist_comm _ _).trans_lt hdist
  let F : S →L[ℝ] W := F₀.mkContinuous ((B * (C₀ + C₁) : ℝ≥0) : ℝ) (fun x => by
    change ‖cls x.val (u₀ x) (hu₀ x)‖ ≤ ((B * (C₀ + C₁) : ℝ≥0) : ℝ) * ‖x.val‖
    exact hnorm_of_bound x.val (u₀ x) (hu₀ x) (B * (C₀ + C₁))
      (hchartBound (e x) (u₀ x) (hu₀ x)))
  let D : LinkSobolev A s →L[ℝ] W := F.extend e
  have hD (x : S) : D (e x) = F x := by
    first
    | exact F.extend_eq e hdense he.isUniformInducing x
    | exact F.extend_eq e hdense he.isInducing x
    | apply ContinuousLinearMap.extend_eq <;>
        first | exact hdense | exact he.isUniformInducing | exact he.isInducing | exact he
  refine ⟨D, ?_⟩
  intro v u hv
  let x : S := ⟨v.val, by
    change v.val ∈ (S : Set V)
    rw [hspan]
    exact ⟨u, hv⟩⟩
  have hex : e x = v := Subtype.ext rfl
  have hvalue : D v = cls x.val u hv := by
    calc
      D v = D (e x) := congrArg (fun y => D y) hex.symm
      _ = F x := hD x
      _ = cls x.val u hv := hf x u hv
  change ∀ᵐ p ∂μ, (D v) p = R u p
  rw [hvalue]
  exact hcls x.val u hv

end

end Schauder
