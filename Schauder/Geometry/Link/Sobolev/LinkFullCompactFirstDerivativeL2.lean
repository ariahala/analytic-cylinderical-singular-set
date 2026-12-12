import Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2
import Schauder.Geometry.Link.Jets.LinkProjectedSectionDerivRecovery
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Jets.LinkProjectedSectionFirstDerivBound

namespace Schauder

open MeasureTheory
open scoped BigOperators ContDiff ENNReal NNReal Topology

private theorem eLpNorm_two_finset_sum_le {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (S : Finset ι) (g : ι → α → ℝ)
    (hg : ∀ a ∈ S, AEStronglyMeasurable (g a) μ) :
    AEStronglyMeasurable (fun p => ∑ a ∈ S, g a p) μ ∧
      eLpNorm (fun p => ∑ a ∈ S, g a p) 2 μ ≤ ∑ a ∈ S, eLpNorm (g a) 2 μ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    constructor
    · exact (measurable_const : Measurable (fun _ : α => (0 : ℝ))).aestronglyMeasurable
    · change eLpNorm (0 : α → ℝ) 2 μ ≤ 0
      simp
  | insert a S ha ih =>
    have hga := hg a (Finset.mem_insert_self a S)
    obtain ⟨hS, hle⟩ := ih fun b hb => hg b (Finset.mem_insert_of_mem hb)
    have hadd :
        eLpNorm (g a + (fun p => ∑ b ∈ S, g b p)) 2 μ ≤
          eLpNorm (g a) 2 μ + eLpNorm (fun p => ∑ b ∈ S, g b p) 2 μ := by
      apply eLpNorm_add_le <;> first | exact hga | exact hS | norm_num
    simp only [Finset.sum_insert ha]
    exact ⟨hga.add hS, hadd.trans (add_le_add le_rfl hle)⟩

private theorem norm_le_sum_euclidean_basis {l d : ℕ} (L : Vec l →L[ℝ] Vec d) :
    ‖L‖ ≤ ∑ a : Fin l, ‖L (EuclideanSpace.single a 1)‖ := by
  let e := EuclideanSpace.basisFun (Fin l) ℝ
  apply L.opNorm_le_bound (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  intro w
  have hw : L w = ∑ a : Fin l, (e.repr w a) • L (e a) := by
    calc
      L w = L (∑ a : Fin l, (e.repr w a) • e a) := by rw [e.sum_repr]
      _ = _ := by simp only [map_sum, map_smul]
  have hc (a : Fin l) : ‖e.repr w a‖ ≤ ‖w‖ :=
    (PiLp.norm_apply_le (e.repr w) a).trans_eq (e.repr.norm_map w)
  calc
    ‖L w‖ = ‖∑ a : Fin l, (e.repr w a) • L (e a)‖ :=
      congrArg (fun z : Vec d => ‖z‖) hw
    _ ≤ ∑ a : Fin l, ‖(e.repr w a) • L (e a)‖ := norm_sum_le _ _
    _ ≤ ∑ a : Fin l, ‖L (EuclideanSpace.single a 1)‖ * ‖w‖ := by
      refine Finset.sum_le_sum fun a _ => ?_
      have ha : e a = (EuclideanSpace.single a 1 : Vec l) := by
        simp only [e, EuclideanSpace.basisFun_apply]
      rw [norm_smul, ha, mul_comm ‖e.repr w a‖]
      exact mul_le_mul_of_nonneg_left (hc a) (norm_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private theorem contDiffOn_fullCompact_sphericalProjection
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) :
    ContDiffOn ℝ 2
      (fun p : Vec l => (sphericalNormalFiber Γ ((A.param i) p)).starProjection)
      (A.param i).source := by
  intro p hp
  exact (A.contDiffAt_sphericalNormalProjection hsphere hp 2).contDiffWithinAt

private theorem norm_chart_basis_vector {l : ℕ} (a : Fin l) :
    ‖(EuclideanSpace.single a (1 : ℝ) : Vec l)‖ = 1 := by
  classical
  let e : Vec l := EuclideanSpace.single a 1
  let s : Fin l → ℝ := Pi.single a 1
  have heval (j : Fin l) : e j = if j = a then 1 else 0 := by
    change s j = _
    by_cases hj : j = a
    · subst j
      simp [s]
    · simp [s, Pi.single_apply, hj, Ne.symm hj]
  have hesq : ‖e‖ ^ 2 = 1 := by
    calc
      ‖e‖ ^ 2 = ∑ j : Fin l, if j = a then (1 : ℝ) else 0 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j = a <;> simp [heval, hj]
      _ = 1 := by simp
  change ‖e‖ = 1
  rw [← Real.sqrt_sq (norm_nonneg e), hesq, Real.sqrt_one]

private theorem norm_fderiv_le_sum_projected_coordinates {l d : ℕ}
    {P : Vec l → Vec d →L[ℝ] Vec d} {f : Vec l → Vec d} {p : Vec l}
    (hP : DifferentiableAt ℝ P p) (hf : DifferentiableAt ℝ f p)
    (hfixed : f =ᶠ[𝓝 p] (fun q => P q (f q)))
    (B : ℝ) (hB : ‖fderiv ℝ P p‖ ≤ B)
    (Q : Fin l → Vec d)
    (hQ : ∀ a : Fin l, P p (fderiv ℝ f p (EuclideanSpace.single a 1)) = Q a) :
    ‖fderiv ℝ f p‖ ≤ ∑ a : Fin l, (‖Q a‖ + B * ‖f p‖) := by
  let D : Vec l →L[ℝ] Vec d := fderiv ℝ f p
  change ‖D‖ ≤ _
  refine (norm_le_sum_euclidean_basis D).trans (Finset.sum_le_sum fun a _ => ?_)
  let e : Vec l := EuclideanSpace.single a 1
  let w : Vec d := D e
  let z : Vec d := P p w
  have hz : z = Q a := hQ a
  have he : ‖e‖ = 1 := norm_chart_basis_vector a
  have hcoord : ‖w‖ ≤ ‖z‖ + ‖fderiv ℝ P p‖ * ‖e‖ * ‖f p‖ :=
    norm_fderiv_projectedSection_le hP hf hfixed e
  change ‖w‖ ≤ _
  calc
    ‖w‖ ≤ ‖z‖ + ‖fderiv ℝ P p‖ * ‖e‖ * ‖f p‖ := hcoord
    _ ≤ ‖Q a‖ + B * ‖f p‖ := by
      rw [hz, he, mul_one]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (norm_nonneg _))

private theorem exists_fullCompact_projection_deriv_bound
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (K : Set (Vec l)) (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ B : ℝ≥0, ∀ p ∈ K,
      DifferentiableAt ℝ
          (fun q : Vec l => (sphericalNormalFiber Γ (A.param i q)).starProjection) p ∧
        ‖fderiv ℝ
          (fun q : Vec l => (sphericalNormalFiber Γ (A.param i q)).starProjection) p‖ ≤
            (B : ℝ) := by
  let P (q : Vec l) : Vec d →L[ℝ] Vec d :=
    (sphericalNormalFiber Γ (A.param i q)).starProjection
  have hP : ContDiffOn ℝ 2 P (A.param i).source :=
    contDiffOn_fullCompact_sphericalProjection A hsphere i
  have hPat (p : Vec l) (hp : p ∈ K) : ContDiffAt ℝ 2 P p :=
    hP.contDiffAt ((A.param i).open_source.mem_nhds (hKi hp))
  have hDP : ContinuousOn (fderiv ℝ P) K := fun p hp =>
    ((hPat p hp).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hNorm : Continuous (fun D : Vec l →L[ℝ] (Vec d →L[ℝ] Vec d) => ‖D‖) :=
    continuous_norm (E := Vec l →L[ℝ] (Vec d →L[ℝ] Vec d))
  have hDPnorm : ContinuousOn (fun p => ‖fderiv ℝ P p‖) K :=
    hNorm.comp_continuousOn hDP
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hDPnorm).bddAbove
  refine ⟨⟨max 0 M, le_max_left _ _⟩, fun p hp => ⟨?_, ?_⟩⟩
  · exact (hPat p hp).differentiableAt (by norm_num)
  · change ‖fderiv ℝ P p‖ ≤ max 0 M
    exact (hM (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)

private theorem eLpNorm_two_norm_add_mul_le {α E : Type*}
    [MeasurableSpace α] [NormedAddCommGroup E] {μ : Measure α}
    (q : α → E) (r : α → ℝ) (b : ℝ≥0) (C₀ C₁ V : ℝ≥0∞)
    (hq : AEStronglyMeasurable q μ)
    (hqn : AEStronglyMeasurable (fun p => ‖q p‖) μ)
    (hbr : AEStronglyMeasurable (fun p => (b : ℝ) * r p) μ)
    (hqLp : eLpNorm q 2 μ ≤ C₁ * V) (hrLp : eLpNorm r 2 μ ≤ C₀ * V) :
    eLpNorm (fun p => ‖q p‖ + (b : ℝ) * r p) 2 μ ≤
      (C₁ + (b : ℝ≥0∞) * C₀) * V := by
  have hq' : eLpNorm (fun p => ‖q p‖) 2 μ ≤ C₁ * V := by
    rw [eLpNorm_norm] <;> first | exact hqLp | exact hq
  have hbLp : eLpNorm (fun p => (b : ℝ) * r p) 2 μ ≤
      (b : ℝ≥0∞) * eLpNorm r 2 μ := by
    have hb : ‖(b : ℝ)‖ₑ = (b : ℝ≥0∞) := by
      rw [← ofReal_norm, Real.norm_of_nonneg b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    rw [← hb]
    change eLpNorm ((b : ℝ) • r) 2 μ ≤ _
    first
    | exact eLpNorm_const_smul_le (b : ℝ) r
    | exact eLpNorm_const_smul_le (c := (b : ℝ))
    | exact (eLpNorm_const_smul (b : ℝ) r).le
    | apply eLpNorm_const_smul_le
  have hscaled : (b : ℝ≥0∞) * eLpNorm r 2 μ ≤ (b : ℝ≥0∞) * (C₀ * V) := by
    gcongr <;> exact hrLp
  calc
    _ ≤ eLpNorm (fun p => ‖q p‖) 2 μ + eLpNorm (fun p => (b : ℝ) * r p) 2 μ := by
      change eLpNorm ((fun p => ‖q p‖) + (fun p => (b : ℝ) * r p)) 2 μ ≤ _
      apply eLpNorm_add_le <;> first | exact hqn | exact hbr | norm_num
    _ ≤ C₁ * V + (b : ℝ≥0∞) * (C₀ * V) :=
      add_le_add hq' (hbLp.trans hscaled)
    _ = _ := by rw [add_mul, mul_assoc]

private theorem eLpNorm_two_le_of_norm_le_sum {α ι E : Type*}
    [MeasurableSpace α] [Fintype ι] [NormedAddCommGroup E]
    {μ : Measure α} (L : α → E) (g : ι → α → ℝ) (C : ι → ℝ≥0) (V : ℝ≥0∞)
    (hL : AEStronglyMeasurable L μ)
    (hg : ∀ a, AEStronglyMeasurable (g a) μ)
    (hmono : ∀ᵐ p ∂μ, ‖L p‖ ≤ ‖∑ a, g a p‖)
    (hgLp : ∀ a, eLpNorm (g a) 2 μ ≤ (C a : ℝ≥0∞) * V) :
    eLpNorm L 2 μ ≤ ((∑ a, C a : ℝ≥0) : ℝ≥0∞) * V := by
  obtain ⟨hGm, hG⟩ := eLpNorm_two_finset_sum_le Finset.univ g (fun a _ => hg a)
  have hmonoₑ : ∀ᵐ p ∂μ, ‖L p‖ₑ ≤ ‖∑ a, g a p‖ₑ := by
    filter_upwards [hmono] with p hp
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hp
  have hcoe (S : Finset ι) :
      ((∑ a ∈ S, C a : ℝ≥0) : ℝ≥0∞) = ∑ a ∈ S, (C a : ℝ≥0∞) := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp only [Finset.sum_insert ha, ENNReal.coe_add, ih]
  calc
    _ ≤ eLpNorm (fun p => ∑ a, g a p) 2 μ := by
      apply eLpNorm_mono_ae <;> first | exact hL | exact hGm | exact hmono | exact hmonoₑ
    _ ≤ ∑ a, eLpNorm (g a) 2 μ := hG
    _ ≤ ∑ a, (C a : ℝ≥0∞) * V := Finset.sum_le_sum fun a _ => hgLp a
    _ = _ := by rw [← Finset.sum_mul, hcoe Finset.univ]

set_option maxHeartbeats 1600000 in
theorem LinkAtlas.exists_eLpNorm_fderiv_le_full_compact_chart
    {l d s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 1 ≤ s)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKi : K ⊆ (A.param i).source) :
    ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (v : LinkJetL2 A s),
      (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v t) p = weightedJetComponent A u t p) →
      eLpNorm (fderiv ℝ (fun p : Vec l => (u.val ((A.param i) p)).val)) 2
        ((volume : Measure (Vec l)).restrict K) ≤
          (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  classical
  let x := A.param i
  let P (p : Vec l) : Vec d →L[ℝ] Vec d := (sphericalNormalFiber Γ (x p)).starProjection
  let μ : Measure (Vec l) := (volume : Measure (Vec l)).restrict K
  let I (a : Fin l) : Fin 1 → Fin l := fun _ => a
  let I₀ : Fin 0 → Fin l := Fin.elim0
  have hKm : MeasurableSet K := hK.measurableSet
  have hcoeff : ∃ b : ℝ≥0, ∀ p ∈ K,
      DifferentiableAt ℝ P p ∧ ‖fderiv ℝ P p‖ ≤ (b : ℝ) :=
    exists_fullCompact_projection_deriv_bound A hsphere i K hK hKi
  obtain ⟨b, hb⟩ := hcoeff
  obtain ⟨C₀, hC₀⟩ :=
    A.exists_eLpNorm_linkChartJet_le_on_compact hsphere (Nat.zero_le s) i K hK hKi I₀
  have hfirst (a : Fin l) :
      ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (v : LinkJetL2 A s),
        (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
          (v t) p = weightedJetComponent A u t p) →
        eLpNorm (fun p => linkChartJet x u.val 1 p (I a)) 2 μ ≤
          (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ :=
    A.exists_eLpNorm_linkChartJet_le_on_compact hsphere hs i K hK hKi (I a)
  choose C₁ hC₁ using hfirst
  let C (a : Fin l) : ℝ≥0 := C₁ a + b * C₀
  refine ⟨∑ a : Fin l, C a, ?_⟩
  intro u v hv
  let f (p : Vec l) : Vec d := (u.val (x p)).val
  let L : Vec l → (Vec l →L[ℝ] Vec d) := fderiv ℝ f
  let Q (a : Fin l) (p : Vec l) : Vec d := linkChartJet x u.val 1 p (I a)
  let r (p : Vec l) : ℝ := ‖f p‖
  let g (a : Fin l) (p : Vec l) : ℝ := ‖Q a p‖ + (b : ℝ) * r p
  let V : ℝ≥0∞ := ENNReal.ofReal ‖v‖
  have hf : ContDiffOn ℝ 1 f x.source := u.property i 1
  have hfixed (p : Vec l) : f p = P p (f p) :=
    ((sphericalNormalFiber Γ (x p)).starProjection_eq_self_iff.mpr
      (u.val (x p)).property).symm
  have hpoint (p : Vec l) (hp : p ∈ K) : ‖L p‖ ≤ ∑ a : Fin l, g a p := by
    obtain ⟨hDp, hBp⟩ := hb p hp
    have hDf : DifferentiableAt ℝ f p :=
      (hf.contDiffAt (x.open_source.mem_nhds (hKi hp))).differentiableAt (by norm_num)
    have hfix : f =ᶠ[𝓝 p] (fun q => P q (f q)) :=
      Filter.Eventually.of_forall hfixed
    let D : Vec l →L[ℝ] Vec d := L p
    let e (a : Fin l) : Vec l := EuclideanSpace.single a 1
    let w (a : Fin l) : Vec d := D (e a)
    have hjet (a : Fin l) : P p (w a) = Q a p := by
      change P p (w a) = linkChartJet x u.val 1 p (I a)
      rw [linkChartJet_one_eq] <;> rfl
    change ‖D‖ ≤ ∑ a : Fin l, g a p
    exact norm_fderiv_le_sum_projected_coordinates hDp hDf hfix (b : ℝ) hBp
      (fun a => Q a p) hjet
  have hLK : ContinuousOn L K := by
    intro p hp
    exact ((hf.contDiffAt (x.open_source.mem_nhds (hKi hp))).continuousAt_fderiv
      (by norm_num)).continuousWithinAt
  have hLm : AEStronglyMeasurable L μ := hLK.aestronglyMeasurable hKm
  have hfK : ContinuousOn f K := hf.continuousOn.mono hKi
  have hfm : AEStronglyMeasurable f μ := hfK.aestronglyMeasurable hKm
  have hr : ContinuousOn r K := hfK.norm
  have hQ (a : Fin l) : ContinuousOn (Q a) K :=
    (A.contDiffOn_linkChartJet hsphere u i 1 (I a) 0).continuousOn.mono hKi
  have hQm (a : Fin l) : AEStronglyMeasurable (Q a) μ :=
    (hQ a).aestronglyMeasurable hKm
  have hQnormm (a : Fin l) : AEStronglyMeasurable (fun p => ‖Q a p‖) μ :=
    (hQ a).norm.aestronglyMeasurable hKm
  have hBr : ContinuousOn (fun p => (b : ℝ) * r p) K := continuousOn_const.mul hr
  have hBrm : AEStronglyMeasurable (fun p => (b : ℝ) * r p) μ :=
    hBr.aestronglyMeasurable hKm
  have hg (a : Fin l) : AEStronglyMeasurable (g a) μ :=
    (hQnormm a).add hBrm
  have hfLp : eLpNorm f 2 μ ≤ (C₀ : ℝ≥0∞) * V := by
    simpa only [linkChartJet] using hC₀ u v hv
  have hrLp : eLpNorm r 2 μ ≤ (C₀ : ℝ≥0∞) * V := by
    change eLpNorm (fun p => ‖f p‖) 2 μ ≤ (C₀ : ℝ≥0∞) * V
    rw [eLpNorm_norm] <;> first | exact hfLp | exact hfm
  have hgLp (a : Fin l) : eLpNorm (g a) 2 μ ≤ (C a : ℝ≥0∞) * V := by
    have hQa : eLpNorm (Q a) 2 μ ≤ (C₁ a : ℝ≥0∞) * V := hC₁ a u v hv
    have hbound := eLpNorm_two_norm_add_mul_le (Q a) r b
      (C₀ : ℝ≥0∞) (C₁ a : ℝ≥0∞) V (hQm a) (hQnormm a) hBrm hQa hrLp
    simpa only [g, C, ENNReal.coe_add, ENNReal.coe_mul] using hbound
  have hmono : ∀ᵐ p ∂μ, ‖L p‖ ≤ ‖∑ a : Fin l, g a p‖ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l)))
      hK.measurableSet] with p hp
    have hnonneg : 0 ≤ ∑ a : Fin l, g a p :=
      Finset.sum_nonneg fun a _ =>
        add_nonneg (norm_nonneg (Q a p)) (mul_nonneg b.coe_nonneg (norm_nonneg (f p)))
    rw [Real.norm_of_nonneg hnonneg]
    exact hpoint p hp
  change eLpNorm L 2 μ ≤ ((∑ a : Fin l, C a : ℝ≥0) : ℝ≥0∞) * V
  exact eLpNorm_two_le_of_norm_le_sum L g C V hLm hg hmono hgLp

end Schauder
