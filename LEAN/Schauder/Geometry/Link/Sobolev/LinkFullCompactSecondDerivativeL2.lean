import Schauder.Geometry.Link.Jets.LinkCompactSecondDerivativeRecovery
import Schauder.Geometry.Link.Sobolev.LinkFullChartCoordinateJetCLM

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

noncomputable section

-- Reuse the operator-space instances when taking the second projection derivative.
noncomputable local instance {l d : ℕ} :
    NormedAddCommGroup (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

noncomputable local instance {l d : ℕ} :
    NormedSpace ℝ (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

private theorem compactSecond_norm_basis_sum {l d : ℕ} (D : Vec l →L[ℝ] Vec d) :
    ‖D‖ ≤ ∑ a : Fin l, ‖D (EuclideanSpace.single a 1)‖ := by
  let e := EuclideanSpace.basisFun (Fin l) ℝ
  apply D.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro v
  have hv : D v = ∑ a : Fin l, (e.repr v a) • D (e a) := by
    calc
      D v = D (∑ a : Fin l, (e.repr v a) • e a) := by rw [e.sum_repr]
      _ = _ := by simp only [map_sum, map_smul]
  calc
    ‖D v‖ = ‖∑ a : Fin l, (e.repr v a) • D (e a)‖ := congrArg norm hv
    _ ≤ ∑ a : Fin l, ‖(e.repr v a) • D (e a)‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin l, ‖D (EuclideanSpace.single a 1)‖ * ‖v‖ := by
      refine Finset.sum_le_sum fun a _ => ?_
      have ha : e a = (EuclideanSpace.single a 1 : Vec l) := by
        simp only [e, EuclideanSpace.basisFun_apply]
      have hc : ‖e.repr v a‖ ≤ ‖v‖ :=
        (PiLp.norm_apply_le (e.repr v) a).trans_eq (e.repr.norm_map v)
      rw [norm_smul, ha, mul_comm ‖e.repr v a‖]
      exact mul_le_mul_of_nonneg_left hc (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem compactSecond_add_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} {A B : ℝ≥0} {V : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hF : eLpNorm f 2 μ ≤ (A : ℝ≥0∞) * V)
    (hG : eLpNorm g 2 μ ≤ (B : ℝ≥0∞) * V) :
    AEStronglyMeasurable (fun p => f p + g p) μ ∧
      eLpNorm (fun p => f p + g p) 2 μ ≤ ((A + B : ℝ≥0) : ℝ≥0∞) * V := by
  refine ⟨hf.add hg, ?_⟩
  calc
    _ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
      change eLpNorm (f + g) 2 μ ≤ _
      apply eLpNorm_add_le <;> first | exact hf | exact hg | norm_num
    _ ≤ (A : ℝ≥0∞) * V + (B : ℝ≥0∞) * V := add_le_add hF hG
    _ = _ := by rw [ENNReal.coe_add, add_mul]

private theorem compactSecond_sum_bound {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (S : Finset ι) (f : ι → α → ℝ) (A : ι → ℝ≥0) (V : ℝ≥0∞)
    (hf : ∀ a ∈ S, AEStronglyMeasurable (f a) μ)
    (hF : ∀ a ∈ S, eLpNorm (f a) 2 μ ≤ (A a : ℝ≥0∞) * V) :
    AEStronglyMeasurable (fun p => ∑ a ∈ S, f a p) μ ∧
      eLpNorm (fun p => ∑ a ∈ S, f a p) 2 μ ≤
        ((∑ a ∈ S, A a : ℝ≥0) : ℝ≥0∞) * V := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨(measurable_const : Measurable (fun _ : α => (0 : ℝ))).aestronglyMeasurable, ?_⟩
    change eLpNorm (0 : α → ℝ) 2 μ ≤ _
    simp
  | insert a S ha ih =>
    obtain ⟨hm, hb⟩ := ih
      (fun b hb => hf b (Finset.mem_insert_of_mem hb))
      (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha] using
      compactSecond_add_bound (hf a (Finset.mem_insert_self a S)) hm
        (hF a (Finset.mem_insert_self a S)) hb

private theorem compactSecond_scale_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} {A : ℝ≥0} {V : ℝ≥0∞} (b : ℝ≥0)
    (hf : AEStronglyMeasurable f μ) (hF : eLpNorm f 2 μ ≤ (A : ℝ≥0∞) * V) :
    AEStronglyMeasurable (fun p => (b : ℝ) * f p) μ ∧
      eLpNorm (fun p => (b : ℝ) * f p) 2 μ ≤ ((b * A : ℝ≥0) : ℝ≥0∞) * V := by
  refine ⟨aestronglyMeasurable_const.mul hf, ?_⟩
  have hb : ‖(b : ℝ)‖ₑ = (b : ℝ≥0∞) := by
    rw [← ofReal_norm, Real.norm_of_nonneg b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hscale : eLpNorm (fun p => (b : ℝ) * f p) 2 μ ≤
      (b : ℝ≥0∞) * eLpNorm f 2 μ := by
    rw [← hb]
    change eLpNorm ((b : ℝ) • f) 2 μ ≤ _
    first
    | exact eLpNorm_const_smul_le (b : ℝ) f
    | exact eLpNorm_const_smul_le (c := (b : ℝ))
    | exact (eLpNorm_const_smul (b : ℝ) f).le
    | apply eLpNorm_const_smul_le
  rw [ENNReal.coe_mul, mul_assoc]
  refine hscale.trans ?_
  gcongr <;> exact hF

private theorem compactSecond_jet_norm_bound {E α : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace α]
    {μ : Measure α} {d : ℕ} (T : E →L[ℝ] Lp (Vec d) 2 μ)
    (w : E) (q : α → Vec d) (hq : ∀ᵐ p ∂μ, (T w) p = q p) :
    AEStronglyMeasurable (fun p => ‖q p‖) μ ∧
      eLpNorm (fun p => ‖q p‖) 2 μ ≤
        (‖T‖₊ : ℝ≥0∞) * ENNReal.ofReal ‖w‖ := by
  have hqm : AEStronglyMeasurable q μ := (Lp.aestronglyMeasurable (T w)).congr hq
  have hfinite : eLpNorm (T w : α → Vec d) 2 μ ≠ ⊤ :=
    (Lp.memLp (T w)).ne
  have hnorm : eLpNorm q 2 μ = ENNReal.ofReal ‖T w‖ := by
    rw [← eLpNorm_congr_ae hq, Lp.norm_def, ENNReal.ofReal_toReal hfinite]
  refine ⟨hqm.norm, ?_⟩
  have hle : eLpNorm q 2 μ ≤ (‖T‖₊ : ℝ≥0∞) * ENNReal.ofReal ‖w‖ := by
    calc
      eLpNorm q 2 μ = ENNReal.ofReal ‖T w‖ := hnorm
      _ ≤ ENNReal.ofReal (‖T‖ * ‖w‖) := ENNReal.ofReal_le_ofReal (T.le_opNorm w)
      _ = (‖T‖₊ : ℝ≥0∞) * ENNReal.ofReal ‖w‖ := by
        rw [ENNReal.ofReal_mul (norm_nonneg T), ← ENNReal.ofReal_coe_nnreal]
        rfl
  rw [eLpNorm_norm] <;> first | exact hle | exact hqm

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem LinkAtlas.exists_eLpNorm_fderiv_fderiv_le_full_compact_chart
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (K : Set (Vec l)) (hK : IsCompact K) (hKsource : K ⊆ (A.param i).source) :
    ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (w : LinkSobolev A 2),
      (∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (w.val t) p = weightedJetComponent A u t p) →
      eLpNorm
        (fun p => fderiv ℝ (fderiv ℝ (fun x : Vec l =>
          (u.val ((A.param i) x)).val)) p)
        2 ((volume : Measure (Vec l)).restrict K) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ‖w‖ := by
  classical
  let x := A.param i
  let μ := (volume : Measure (Vec l)).restrict K
  let P (p : Vec l) : Vec d →L[ℝ] Vec d := (sphericalNormalFiber Γ (x p)).starProjection
  let I₀ : Fin 0 → Fin l := Fin.elim0
  let I₁ (a : Fin l) : Fin 1 → Fin l := fun _ => a
  let Rep (w : LinkSobolev A 2) (u : SmoothNormalSection A) : Prop :=
    ∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (w.val t) p = weightedJetComponent A u t p
  have hrecover (j : ℕ) (hj : j ≤ 2) (I : Fin j → Fin l) :
      ∃ T : LinkSobolev A 2 →L[ℝ] Lp (Vec d) 2 μ,
        ∀ w u, Rep w u → ∀ᵐ p ∂μ, (T w) p = linkChartJet x u.val j p I :=
    A.exists_fullChartCoordinateJetCLM hsphere hj i I K hK hKsource
  obtain ⟨T₀, hT₀⟩ := hrecover 0 (by decide) I₀
  choose T₁ hT₁ using fun a : Fin l => hrecover 1 (by decide) (I₁ a)
  choose T₂ hT₂ using fun I : Fin 2 → Fin l => hrecover 2 le_rfl I

  obtain ⟨M, hM, hsecond⟩ :=
    A.exists_norm_fderiv_fderiv_le_coordinateJet_on_compact hsphere i K hK hKsource
  have hP : ContDiffOn ℝ 2 P x.source := fun p hp =>
    (A.contDiffAt_sphericalNormalProjection hsphere hp 2).contDiffWithinAt
  obtain ⟨B, hB, hprojection⟩ :=
    exists_bound_projection_fderiv_fderiv_on_compact
      (l := l) (d := d) (U := x.source) (K := K) x.open_source hK hKsource P hP
  let m : ℝ≥0 := ⟨M, hM⟩
  let b : ℝ≥0 := ⟨1 + (l : ℝ) * B,
    add_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) hB)⟩
  let C₁ : ℝ≥0 := ∑ a : Fin l, ‖T₁ a‖₊
  let C₂ : ℝ≥0 := ∑ I : Fin 2 → Fin l, ‖T₂ I‖₊
  refine ⟨m * (b * ‖T₀‖₊ + C₁ + C₂), ?_⟩
  intro u w hw

  let f (p : Vec l) : Vec d := (u.val (x p)).val
  let H := fderiv ℝ (fderiv ℝ f)
  let g₀ (p : Vec l) : ℝ := ‖f p‖
  let g₁ (a : Fin l) (p : Vec l) : ℝ := ‖linkChartJet x u.val 1 p (I₁ a)‖
  let g₂ (I : Fin 2 → Fin l) (p : Vec l) : ℝ := ‖linkChartJet x u.val 2 p I‖
  let V := ENNReal.ofReal ‖w‖
  let G (p : Vec l) : ℝ :=
    (b : ℝ) * g₀ p + (∑ a : Fin l, g₁ a p) + (∑ I : Fin 2 → Fin l, g₂ I p)
  have hf : ContDiffOn ℝ 2 f x.source := u.property i 2
  have hfixed : ∀ p, P p (f p) = f p := fun p =>
    (sphericalNormalFiber Γ (x p)).starProjection_eq_self_iff.mpr
      (u.val (x p)).property
  have hfirst (p : Vec l) (hp : p ∈ K) :
      ‖fderiv ℝ f p‖ ≤ (∑ a : Fin l, g₁ a p) + (l : ℝ) * B * g₀ p := by
    have hsource := x.open_source.mem_nhds (hKsource hp)
    have hPd := (hP.contDiffAt hsource).differentiableAt (by norm_num)
    have hfd := (hf.contDiffAt hsource).differentiableAt (by norm_num)
    have hDP : ‖fderiv ℝ P p‖ ≤ B :=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ P) p))).trans
        (hprojection p hp)
    calc
      _ ≤ ∑ a : Fin l, ‖fderiv ℝ f p (EuclideanSpace.single a 1)‖ :=
        compactSecond_norm_basis_sum _
      _ ≤ ∑ a : Fin l, (g₁ a p + B * g₀ p) := by
        refine Finset.sum_le_sum fun a _ => ?_
        let e : Vec l := EuclideanSpace.single a 1
        have he : ‖e‖ = 1 := by
          simpa only [e, EuclideanSpace.basisFun_apply] using
            (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one a
        have hjet : P p (fderiv ℝ f p e) = linkChartJet x u.val 1 p (I₁ a) := by
          rw [linkChartJet_one_eq] <;> rfl
        have h := norm_fderiv_le_projected_add_of_eventually_fixed hPd hfd
          (Filter.Eventually.of_forall hfixed) e
        rw [he, mul_one, hjet] at h
        exact h.trans (add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hDP (norm_nonneg (f p))))
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_assoc]
  have hpoint (p : Vec l) (hp : p ∈ K) : ‖H p‖ ≤ (m : ℝ) * G p := by
    have h := hsecond u p hp
    change ‖H p‖ ≤ (m : ℝ) *
      (g₀ p + ‖fderiv ℝ f p‖ + ∑ I : Fin 2 → Fin l, g₂ I p) at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ m.coe_nonneg)
    calc
      _ ≤ g₀ p + ((∑ a : Fin l, g₁ a p) + (l : ℝ) * B * g₀ p) +
          (∑ I : Fin 2 → Fin l, g₂ I p) :=
        add_le_add (add_le_add le_rfl (hfirst p hp)) le_rfl
      _ = G p := by
        change _ = (1 + (l : ℝ) * B) * g₀ p + (∑ a : Fin l, g₁ a p) +
          (∑ I : Fin 2 → Fin l, g₂ I p)
        ring

  have h₀ : ∀ᵐ p ∂μ, (T₀ w) p = f p := by
    simpa only [linkChartJet, f] using hT₀ w u hw
  obtain ⟨hm₀, hb₀⟩ := compactSecond_jet_norm_bound T₀ w f h₀
  obtain ⟨hmb, hbb⟩ := compactSecond_scale_bound b hm₀ hb₀
  have h₁ (a : Fin l) :
      AEStronglyMeasurable (g₁ a) μ ∧
        eLpNorm (g₁ a) 2 μ ≤ (‖T₁ a‖₊ : ℝ≥0∞) * V :=
    compactSecond_jet_norm_bound (T₁ a) w _ (hT₁ a w u hw)
  have h₂ (I : Fin 2 → Fin l) :
      AEStronglyMeasurable (g₂ I) μ ∧
        eLpNorm (g₂ I) 2 μ ≤ (‖T₂ I‖₊ : ℝ≥0∞) * V :=
    compactSecond_jet_norm_bound (T₂ I) w _ (hT₂ I w u hw)
  obtain ⟨hm₁, hb₁⟩ := compactSecond_sum_bound Finset.univ g₁ (fun a => ‖T₁ a‖₊) V
    (fun a _ => (h₁ a).1) (fun a _ => (h₁ a).2)
  obtain ⟨hm₂, hb₂⟩ := compactSecond_sum_bound Finset.univ g₂ (fun I => ‖T₂ I‖₊) V
    (fun I _ => (h₂ I).1) (fun I _ => (h₂ I).2)
  obtain ⟨hm₀₁, hb₀₁⟩ := compactSecond_add_bound hmb hm₁ hbb hb₁
  have hG : AEStronglyMeasurable G μ ∧
      eLpNorm G 2 μ ≤ ((b * ‖T₀‖₊ + C₁ + C₂ : ℝ≥0) : ℝ≥0∞) * V :=
    compactSecond_add_bound hm₀₁ hm₂ hb₀₁ hb₂
  obtain ⟨hmG, hbG⟩ := compactSecond_scale_bound m hG.1 hG.2
  letI : NormedAddCommGroup (Vec l →L[ℝ] (Vec l →L[ℝ] Vec d)) := inferInstance
  have hHcont : ContinuousOn H K := by
    intro p hp
    have hfp : ContDiffAt ℝ 2 f p :=
      hf.contDiffAt (x.open_source.mem_nhds (hKsource hp))
    have hDf : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
      hfp.fderiv_right (by decide)
    exact (hDf.continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hHnorm : AEStronglyMeasurable (fun p => ‖H p‖) μ :=
    hHcont.norm.aestronglyMeasurable hK.measurableSet
  have hmono : ∀ᵐ p ∂μ, ‖(‖H p‖ : ℝ)‖ ≤ ‖(m : ℝ) * G p‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l))) hK.measurableSet]
      with p hp
    rw [Real.norm_of_nonneg (norm_nonneg (H p))]
    exact (hpoint p hp).trans (le_abs_self _)
  change eLpNorm H 2 μ ≤ _
  calc
    eLpNorm H 2 μ = eLpNorm (fun p => ‖H p‖) 2 μ := by
      symm
      apply eLpNorm_norm (f := H) <;>
        exact hHcont.aestronglyMeasurable hK.measurableSet
    _ ≤ eLpNorm (fun p => (m : ℝ) * G p) 2 μ := by
      apply eLpNorm_mono_ae <;>
        first | exact hmono | exact hHnorm | exact hmG
    _ ≤ _ := hbG

end

end Schauder
