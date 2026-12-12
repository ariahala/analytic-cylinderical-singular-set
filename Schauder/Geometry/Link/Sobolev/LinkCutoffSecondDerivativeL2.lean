import Schauder.Geometry.Link.Sobolev.LinkFullCompactSecondDerivativeL2
import Schauder.Geometry.Link.Sobolev.LinkFullCompactFirstDerivativeL2
import Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2

namespace Schauder

open MeasureTheory
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

private theorem cutoff_contDiffAt_fderiv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p : E} (hf : ContDiffAt ℝ 2 f p) :
    ContDiffAt ℝ 1 (fderiv ℝ f) p :=
  hf.fderiv_right (by decide)

private theorem cutoff_hasFDerivAt_apply_const {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : E → E →L[ℝ] F} {D : E →L[ℝ] E →L[ℝ] F} {p : E}
    (h : HasFDerivAt L D p) (b : E) :
    HasFDerivAt (fun q => L q b) (D.flip b) p := by
  let ev : (E →L[ℝ] F) →L[ℝ] F :=
    (ContinuousLinearMap.id ℝ (E →L[ℝ] F)).flip b
  change HasFDerivAt (ev ∘ L) (ev.comp D) p
  exact ev.hasFDerivAt.comp p h

private theorem cutoff_norm_smul_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {c : ℝ} {z : F} {A B : ℝ} (hc : ‖c‖ ≤ A) (hz : ‖z‖ ≤ B) :
    ‖c • z‖ ≤ A * B := by
  rw [norm_smul]
  exact mul_le_mul hc hz (norm_nonneg z) ((norm_nonneg c).trans hc)

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
private theorem cutoff_norm_second_product_le {l d : ℕ}
    {U : Set (Vec l)} {p : Vec l} {χ : Vec l → ℝ} {f : Vec l → Vec d} {B : ℝ}
    (hU : IsOpen U) (hp : p ∈ U) (hχ : ContDiff ℝ 2 χ) (hf : ContDiffOn ℝ 2 f U)
    (hB : 0 ≤ B) (h₀ : ‖χ p‖ ≤ B) (h₁ : ‖fderiv ℝ χ p‖ ≤ B)
    (h₂ : ‖fderiv ℝ (fderiv ℝ χ) p‖ ≤ B) :
    ‖fderiv ℝ (fderiv ℝ (fun q => χ q • f q)) p‖ ≤
      B * ‖fderiv ℝ (fderiv ℝ f) p‖ +
        (2 * B) * ‖fderiv ℝ f p‖ + B * ‖f p‖ := by
  let g (q : Vec l) := χ q • f q
  let D := fderiv ℝ f
  let H := fderiv ℝ D p
  let Dχ := fderiv ℝ χ
  let Hχ := fderiv ℝ Dχ p
  let G := fderiv ℝ (fderiv ℝ g) p
  have hχp : ContDiffAt ℝ 2 χ p := hχ.contDiffAt
  have hfp : ContDiffAt ℝ 2 f p := hf.contDiffAt (hU.mem_nhds hp)
  have hgp : ContDiffAt ℝ 2 g p := hχp.smul hfp
  have hdχ : HasFDerivAt χ (Dχ p) p :=
    (hχp.differentiableAt (by norm_num)).hasFDerivAt
  have hdf : HasFDerivAt f (D p) p :=
    (hfp.differentiableAt (by norm_num)).hasFDerivAt
  have hDχ : HasFDerivAt Dχ Hχ p :=
    ((cutoff_contDiffAt_fderiv hχp).differentiableAt (by norm_num)).hasFDerivAt
  have hD : HasFDerivAt D H p :=
    ((cutoff_contDiffAt_fderiv hfp).differentiableAt (by norm_num)).hasFDerivAt
  have hG : HasFDerivAt (fderiv ℝ g) G p :=
    ((cutoff_contDiffAt_fderiv hgp).differentiableAt (by norm_num)).hasFDerivAt
  have hproduct (a b : Vec l) :
      G a b = (χ p • H a b + Dχ p a • D p b) +
        (Dχ p b • D p a + Hχ a b • f p) := by
    have hfirst : (fun q => fderiv ℝ g q b) =ᶠ[𝓝 p]
        (fun q => χ q • D q b + Dχ q b • f q) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      have hcq := ((hχ.contDiffAt (x := q)).differentiableAt (by norm_num)).hasFDerivAt
      have hfq :=
        ((hf.contDiffAt (hU.mem_nhds hq)).differentiableAt (by norm_num)).hasFDerivAt
      change fderiv ℝ (χ • f) q b = _
      rw [(hcq.smul hfq).fderiv]
      simp only [D, Dχ, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smulRight_apply, add_comm]
    have heval := cutoff_hasFDerivAt_apply_const hG b
    have hsum := (hdχ.smul (cutoff_hasFDerivAt_apply_const hD b)).add
      ((cutoff_hasFDerivAt_apply_const hDχ b).smul hdf)
    calc
      G a b = fderiv ℝ (fun q => fderiv ℝ g q b) p a := by
        rw [heval.fderiv] <;> rfl
      _ = _ := by
        rw [hfirst.fderiv_eq]
        change fderiv ℝ (χ • (fun q => D q b) + (fun q => Dχ q b) • f) p a = _
        rw [hsum.fderiv]
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, add_comm]
  have hbound : 0 ≤ B * ‖H‖ + (2 * B) * ‖D p‖ + B * ‖f p‖ := by positivity
  change ‖G‖ ≤ B * ‖H‖ + (2 * B) * ‖D p‖ + B * ‖f p‖
  refine G.opNorm_le_bound hbound fun a => ?_
  refine (G a).opNorm_le_bound (mul_nonneg hbound (norm_nonneg a)) fun b => ?_
  have hHa : ‖H a b‖ ≤ ‖H‖ * ‖a‖ * ‖b‖ :=
    ((H a).le_opNorm b).trans
      (mul_le_mul_of_nonneg_right (H.le_opNorm a) (norm_nonneg b))
  have hHχa : ‖Hχ a b‖ ≤ B * ‖a‖ * ‖b‖ :=
    ((Hχ a).le_opNorm b).trans (mul_le_mul_of_nonneg_right
      ((Hχ.le_opNorm a).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg a)))
      (norm_nonneg b))
  have hDχc (c : Vec l) : ‖Dχ p c‖ ≤ B * ‖c‖ :=
    ((Dχ p).le_opNorm c).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg c))
  calc
    ‖G a b‖ ≤ (‖χ p • H a b‖ + ‖Dχ p a • D p b‖) +
        (‖Dχ p b • D p a‖ + ‖Hχ a b • f p‖) := by
      rw [hproduct a b]
      exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (B * (‖H‖ * ‖a‖ * ‖b‖) + (B * ‖a‖) * (‖D p‖ * ‖b‖)) +
        ((B * ‖b‖) * (‖D p‖ * ‖a‖) + (B * ‖a‖ * ‖b‖) * ‖f p‖) :=
      add_le_add
        (add_le_add (cutoff_norm_smul_le h₀ hHa)
          (cutoff_norm_smul_le (hDχc a) ((D p).le_opNorm b)))
        (add_le_add (cutoff_norm_smul_le (hDχc b) ((D p).le_opNorm a))
          (cutoff_norm_smul_le hHχa le_rfl))
    _ = _ := by ring

private theorem cutoff_fderiv_eq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {p : E} (h : f =ᶠ[𝓝 p] fun _ => 0) :
    fderiv ℝ f p = 0 := by
  rw [h.fderiv_eq]
  simp

private theorem cutoff_eLpNorm_norm {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] {ρ : Measure α}
    (f : α → E) (hf : AEStronglyMeasurable f ρ) :
    eLpNorm (fun p => ‖f p‖) 2 ρ = eLpNorm f 2 ρ := by
  have hfn : AEStronglyMeasurable (fun p => ‖f p‖) ρ := hf.norm
  first
  | apply eLpNorm_norm (f := f) <;> exact hf
  | have h₂₀ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h₂_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    have henorm (p : α) : ‖(‖f p‖ : ℝ)‖ₑ = ‖f p‖ₑ := by
      rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg (f p)), ofReal_norm]
    rw [eLpNorm_eq_eLpNorm' h₂₀ h₂_top hfn, eLpNorm_eq_eLpNorm' h₂₀ h₂_top hf]
    simp only [eLpNorm', henorm]

private theorem cutoff_scaled_norm_bound {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    {f : α → E} {C : ℝ≥0} {V : ℝ≥0∞} (b : ℝ≥0)
    (hf : AEStronglyMeasurable f μ) (hF : eLpNorm f 2 μ ≤ (C : ℝ≥0∞) * V) :
    AEStronglyMeasurable (fun p => (b : ℝ) * ‖f p‖) μ ∧
      eLpNorm (fun p => (b : ℝ) * ‖f p‖) 2 μ ≤ ((b * C : ℝ≥0) : ℝ≥0∞) * V := by
  refine ⟨aestronglyMeasurable_const.mul hf.norm, ?_⟩
  have hb : ‖(b : ℝ)‖ₑ = (b : ℝ≥0∞) := by
    rw [← ofReal_norm, Real.norm_of_nonneg b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  have hnorm : eLpNorm (fun p => ‖f p‖) 2 μ ≤ (C : ℝ≥0∞) * V :=
    (cutoff_eLpNorm_norm f hf).le.trans hF
  have hscale : eLpNorm (fun p => (b : ℝ) * ‖f p‖) 2 μ ≤
      (b : ℝ≥0∞) * eLpNorm (fun p => ‖f p‖) 2 μ := by
    rw [← hb]
    change eLpNorm ((b : ℝ) • (fun p => ‖f p‖)) 2 μ ≤ _
    first
    | exact eLpNorm_const_smul_le (b : ℝ) (fun p => ‖f p‖)
    | exact eLpNorm_const_smul_le (c := (b : ℝ))
    | exact (eLpNorm_const_smul (b : ℝ) (fun p => ‖f p‖)).le
    | apply eLpNorm_const_smul_le
  rw [ENNReal.coe_mul, mul_assoc]
  refine hscale.trans ?_
  gcongr <;> exact hnorm

private theorem cutoff_add_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f g : α → ℝ} {C D : ℝ≥0} {V : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hF : eLpNorm f 2 μ ≤ (C : ℝ≥0∞) * V)
    (hG : eLpNorm g 2 μ ≤ (D : ℝ≥0∞) * V) :
    AEStronglyMeasurable (fun p => f p + g p) μ ∧
      eLpNorm (fun p => f p + g p) 2 μ ≤ ((C + D : ℝ≥0) : ℝ≥0∞) * V := by
  refine ⟨hf.add hg, ?_⟩
  calc
    _ ≤ eLpNorm f 2 μ + eLpNorm g 2 μ := by
      change eLpNorm (f + g) 2 μ ≤ _
      apply eLpNorm_add_le <;> first | exact hf | exact hg | norm_num
    _ ≤ (C : ℝ≥0∞) * V + (D : ℝ≥0∞) * V := add_le_add hF hG
    _ = _ := by rw [ENNReal.coe_add, add_mul]

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem LinkAtlas.exists_eLpNorm_cutoff_fderiv_fderiv_le {l d : ℕ}
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKs : K ⊆ (A.param i).source) (χ : Vec l → ℝ)
    (hχ : ContDiff ℝ 2 χ) (hsupp : Function.support χ ⊆ K) :
    ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (v : LinkSobolev A 2),
      (∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v.val t) p = weightedJetComponent A u t p) →
      eLpNorm (fderiv ℝ (fderiv ℝ (fun p : Vec l =>
        χ p • (u.val ((A.param i) p)).val))) 2 (volume : Measure (Vec l)) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  let x := A.param i
  let μ : Measure (Vec l) := volume
  let ν : Measure (Vec l) := μ.restrict K
  let I₀ : Fin 0 → Fin l := Fin.elim0
  have hKm : MeasurableSet K := hK.measurableSet
  obtain ⟨C₀, hC₀⟩ :=
    A.exists_eLpNorm_linkChartJet_le_on_compact hsphere (Nat.zero_le 2) i K hK hKs I₀
  obtain ⟨C₁, hC₁⟩ :=
    A.exists_eLpNorm_fderiv_le_full_compact_chart hsphere (s := 2) (by decide) i K hK hKs
  obtain ⟨C₂, hC₂⟩ :=
    A.exists_eLpNorm_fderiv_fderiv_le_full_compact_chart hsphere i K hK hKs
  let P (p : Vec l) : ℝ :=
    ‖χ p‖ + ‖fderiv ℝ χ p‖ + ‖fderiv ℝ (fderiv ℝ χ) p‖
  have hDχ : ContinuousOn (fderiv ℝ χ) K := fun p _ =>
    (cutoff_contDiffAt_fderiv (hχ.contDiffAt (x := p))).continuousAt.continuousWithinAt
  have hHχ : ContinuousOn (fderiv ℝ (fderiv ℝ χ)) K := fun p _ =>
    ((cutoff_contDiffAt_fderiv (hχ.contDiffAt (x := p))).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hHχnorm : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ χ) p‖) K :=
    (continuous_norm (E := Vec l →L[ℝ] Vec l →L[ℝ] ℝ)).comp_continuousOn hHχ
  have hP : ContinuousOn P K := (hχ.continuous.continuousOn.norm.add hDχ.norm).add hHχnorm
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hP).bddAbove
  let B : ℝ≥0 := ⟨max 0 M, le_max_left _ _⟩
  have hB (p : Vec l) (hp : p ∈ K) : P p ≤ (B : ℝ) :=
    (hM (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)
  refine ⟨B * C₂ + (2 * B) * C₁ + B * C₀, ?_⟩
  intro u v hv
  let f (p : Vec l) : Vec d := (u.val (x p)).val
  let g (p : Vec l) : Vec d := χ p • f p
  let D := fderiv ℝ f
  let H := fderiv ℝ D
  let G := fderiv ℝ (fderiv ℝ g)
  let V := ENNReal.ofReal ‖v‖
  let R (p : Vec l) : ℝ :=
    (B : ℝ) * ‖H p‖ + ((2 * B : ℝ≥0) : ℝ) * ‖D p‖ + (B : ℝ) * ‖f p‖
  have hf : ContDiffOn ℝ 2 f x.source := u.property i 2
  have hfp (p : Vec l) (hp : p ∈ K) : ContDiffAt ℝ 2 f p :=
    hf.contDiffAt (x.open_source.mem_nhds (hKs hp))
  have hfm : AEStronglyMeasurable f ν :=
    (hf.continuousOn.mono hKs).aestronglyMeasurable hKm
  have hDcont : ContinuousOn D K := fun p hp =>
    (cutoff_contDiffAt_fderiv (hfp p hp)).continuousAt.continuousWithinAt
  have hHcont : ContinuousOn H K := fun p hp =>
    ((cutoff_contDiffAt_fderiv (hfp p hp)).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hGat (p : Vec l) (hp : p ∈ K) : ContinuousAt G p := by
    have hg : ContDiffAt ℝ 2 g p := hχ.contDiffAt.smul (hfp p hp)
    exact (cutoff_contDiffAt_fderiv hg).continuousAt_fderiv (by norm_num)
  have hGcont : ContinuousOn G K := fun p hp => (hGat p hp).continuousWithinAt
  have hvnorm : ‖v.val‖ = ‖v‖ := by
    with_unfolding_all rfl
  have h₀ : eLpNorm f 2 ν ≤ (C₀ : ℝ≥0∞) * V := by
    simpa only [linkChartJet, f, x, ν, μ, V, hvnorm] using hC₀ u v.val hv
  have h₁ : eLpNorm D 2 ν ≤ (C₁ : ℝ≥0∞) * V := by
    simpa only [D, f, x, ν, μ, V, hvnorm] using hC₁ u v.val hv
  have h₂ : eLpNorm H 2 ν ≤ (C₂ : ℝ≥0∞) * V := hC₂ u v hv
  have hHm : AEStronglyMeasurable H ν := hHcont.aestronglyMeasurable hKm
  obtain ⟨hm₂, hb₂⟩ := cutoff_scaled_norm_bound (f := H) B hHm h₂
  obtain ⟨hm₁, hb₁⟩ :=
    cutoff_scaled_norm_bound (2 * B) (hDcont.aestronglyMeasurable hKm) h₁
  obtain ⟨hm₀, hb₀⟩ := cutoff_scaled_norm_bound B hfm h₀
  obtain ⟨hm₂₁, hb₂₁⟩ := cutoff_add_bound hm₂ hm₁ hb₂ hb₁
  have hR : AEStronglyMeasurable R ν ∧
      eLpNorm R 2 ν ≤ ((B * C₂ + (2 * B) * C₁ + B * C₀ : ℝ≥0) : ℝ≥0∞) * V :=
    cutoff_add_bound hm₂₁ hm₀ hb₂₁ hb₀
  have hmono : ∀ᵐ p ∂ν, ‖G p‖ ≤ ‖R p‖ := by
    filter_upwards [ae_restrict_mem (μ := μ) hKm] with p hp
    have hb := hB p hp
    change ‖χ p‖ + ‖fderiv ℝ χ p‖ + ‖fderiv ℝ (fderiv ℝ χ) p‖ ≤ (B : ℝ) at hb
    have hb₀' : ‖χ p‖ ≤ (B : ℝ) :=
      (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ χ p))).trans
        ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ χ) p))).trans hb)
    have hb₁' : ‖fderiv ℝ χ p‖ ≤ (B : ℝ) :=
      (le_add_of_nonneg_left (norm_nonneg (χ p))).trans
        ((le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ χ) p))).trans hb)
    have hb₂' : ‖fderiv ℝ (fderiv ℝ χ) p‖ ≤ (B : ℝ) :=
      (le_add_of_nonneg_left (add_nonneg (norm_nonneg (χ p))
        (norm_nonneg (fderiv ℝ χ p)))).trans hb
    have hpoint : ‖G p‖ ≤ R p := by
      simpa only [R, NNReal.coe_mul, NNReal.coe_ofNat] using
        (cutoff_norm_second_product_le x.open_source (hKs hp) hχ hf
          B.coe_nonneg hb₀' hb₁' hb₂')
    exact hpoint.trans (le_abs_self _)
  have hGmν : AEStronglyMeasurable G ν := hGcont.aestronglyMeasurable hKm
  have hGR : eLpNorm G 2 ν ≤ eLpNorm R 2 ν := by
    apply eLpNorm_mono_eNorm_ae (f := G) (g := R) hGmν
    filter_upwards [hmono] with p hp
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hp
  have hν : eLpNorm G 2 ν ≤
      ((B * C₂ + (2 * B) * C₁ + B * C₀ : ℝ≥0) : ℝ≥0∞) * V :=
    hGR.trans hR.2
  have hlocal (p : Vec l) (hp : p ∈ Kᶜ) : g =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hp] with q hq
    have hz : χ q = 0 := by
      by_contra hn
      exact hq (hsupp hn)
    change χ q • f q = 0
    rw [hz, zero_smul]
  have hzero (p : Vec l) (hp : p ∉ K) : G p = 0 := by
    apply cutoff_fderiv_eq_zero
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show p ∈ Kᶜ from hp)] with q hq
    exact cutoff_fderiv_eq_zero (hlocal q hq)
  have hGglobal : Continuous G := by
    rw [continuous_iff_continuousAt]
    intro p
    by_cases hp : p ∈ K
    · exact hGat p hp
    · have hGlocal : G =ᶠ[𝓝 p] (fun _ => 0) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (show p ∈ Kᶜ from hp)]
          with q hq
        exact hzero q hq
      exact (continuousAt_congr hGlocal).mpr continuousAt_const
  have hGmμ : AEStronglyMeasurable G μ := hGglobal.aestronglyMeasurable
  let S (p : Vec l) : ℝ := ‖G p‖
  have hindicator : S = K.indicator S := by
    funext p
    by_cases hp : p ∈ K
    · rw [Set.indicator_of_mem hp]
    · rw [Set.indicator_of_notMem hp]
      change ‖G p‖ = 0
      rw [hzero p hp]
      exact @norm_zero (Vec l →L[ℝ] Vec l →L[ℝ] Vec d) _
  have hwhole : eLpNorm G 2 μ = eLpNorm G 2 ν := by
    calc
      eLpNorm G 2 μ = eLpNorm S 2 μ := (cutoff_eLpNorm_norm G hGmμ).symm
      _ = eLpNorm (K.indicator S) 2 μ :=
        congrArg (fun F => eLpNorm F 2 μ) hindicator
      _ = eLpNorm S 2 ν := by
        change eLpNorm (K.indicator S) 2 μ = eLpNorm S 2 (μ.restrict K)
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hKm.nullMeasurableSet]
      _ = eLpNorm G 2 ν := cutoff_eLpNorm_norm G hGmν
  change eLpNorm G 2 μ ≤ _
  exact hwhole.le.trans hν

end

end Schauder
