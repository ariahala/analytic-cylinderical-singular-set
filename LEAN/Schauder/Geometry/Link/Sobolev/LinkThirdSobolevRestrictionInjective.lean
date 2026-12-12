import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction
import Schauder.Geometry.Link.Sobolev.LinkFullChartCoordinateJetCLM
import Schauder.Geometry.Link.Sobolev.LinkCompactCoordinateJetDerivativeCLM
import Schauder.Geometry.Link.Jets.LinkCompactFrameJetCoordinateBound
import Schauder.Geometry.Link.Sobolev.LinkLocalWeakDerivativeLimit
import Schauder.Geometry.Link.Sobolev.LinkSphericalSmoothJetsSpan
import Schauder.Geometry.Link.Sobolev.LinkFirstSobolevValueInjective
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open Filter MeasureTheory TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

private abbrev ThirdRep {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (s : ℕ) (z : LinkSobolev A s) (u : SmoothNormalSection A) :=
  ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
    (z.val t) p = weightedJetComponent A u t p

private theorem third_lp_norm_mono {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α}
    (f : Lp E 2 μ) (g : Lp F 2 μ) (h : ∀ᵐ p ∂μ, ‖f p‖ ≤ ‖g p‖) :
    ‖f‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp g).ne
  have hₑ : ∀ᵐ p ∂μ, ‖f p‖ₑ ≤ ‖g p‖ₑ := by
    filter_upwards [h] with p hp
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hp
  apply eLpNorm_mono_ae <;>
    first | exact h | exact hₑ | exact Lp.aestronglyMeasurable f |
      exact Lp.aestronglyMeasurable g

private def third_normLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f : Lp E 2 μ) : Lp ℝ 2 μ :=
  (Lp.memLp f).norm.toLp (fun p => ‖f p‖)

private theorem third_normLp_ae {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (f : Lp E 2 μ) :
    (third_normLp f : α → ℝ) =ᵐ[μ] fun p => ‖f p‖ :=
  MemLp.coeFn_toLp _

private theorem third_normLp_tendsto_zero {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : ℕ → Lp E 2 μ}
    (h : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => third_normLp (f n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_zero_iff_norm_tendsto_zero.mp h)
  apply third_lp_norm_mono
  filter_upwards [third_normLp_ae (f n)] with p hp
  rw [hp, Real.norm_of_nonneg (norm_nonneg (f n p))]

private theorem third_sum_normLp_ae {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) (f : ι → Lp E 2 μ) :
    ∀ᵐ p ∂μ, (∑ i ∈ s, third_normLp (f i)) p = ∑ i ∈ s, ‖f i p‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ (2 : ℝ≥0∞) μ] with p hp
    simpa only [Pi.zero_apply] using hp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (third_normLp (f i)) (∑ j ∈ s, third_normLp (f j)),
      third_normLp_ae (f i), ih] with p hadd h₁ h₂
    simpa only [Pi.add_apply, h₁, h₂] using hadd

private theorem third_sum_normLp_tendsto_zero {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι) (f : ι → ℕ → Lp E 2 μ)
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ i ∈ s, third_normLp (f i n)) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Lp ℝ 2 μ)) atTop (𝓝 0))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi, add_zero] using
      (third_normLp_tendsto_zero (hf i)).add ih

private theorem third_openRestriction {l : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Opens (Vec l)) (K : Set (Vec l)) (hUK : (U : Set (Vec l)) ⊆ K) :
    ∃ R : Lp E 2 ((volume : Measure (Vec l)).restrict K) →L[ℝ]
        Lp E 2 ((volume : Measure (Vec l)).restrict U),
      ∀ f, (R f : Vec l → E) =ᵐ[(volume : Measure (Vec l)).restrict U] f := by
  have hμ : ((volume : Measure (Vec l)).restrict K).restrict U =
      (volume : Measure (Vec l)).restrict U := by
    rw [Measure.restrict_restrict U.isOpen.measurableSet]
    first | rw [Set.inter_eq_left.mpr hUK] | rw [Set.inter_eq_right.mpr hUK]
  rw [← hμ]
  exact ⟨LpToLpRestrictCLM (Vec l) E ℝ (volume.restrict K) 2 U,
    fun f => LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) f⟩

private theorem third_ae_on_open {l : ℕ} {U : Opens (Vec l)} {K : Set (Vec l)}
    (hUK : (U : Set (Vec l)) ⊆ K) {P : Vec l → Prop}
    (h : ∀ᵐ p ∂((volume : Measure (Vec l)).restrict K), P p) :
    ∀ᵐ p ∂((volume : Measure (Vec l)).restrict U), P p :=
  ae_mono (Measure.restrict_mono hUK le_rfl) h

set_option maxHeartbeats 800000 in
private theorem third_coordinate_limits {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkSobolev A 3) (hv : lowerLinkSobolevCLM A (show 2 ≤ 3 by decide) v = 0)
    (z : ℕ → LinkSobolev A 3) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → SmoothNormalSection A) (hu : ∀ n, ThirdRep A 3 (z n) (u n))
    (i : Fin A.count) (I : Fin 2 → Fin l) (U : Opens (Vec l)) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) (hUK : (U : Set (Vec l)) ⊆ K) :
    let μ := (volume : Measure (Vec l)).restrict U
    let f (n : ℕ) (p : Vec l) := linkChartJet (A.param i) (u n).val 2 p I
    ∃ Q : ℕ → Lp (Vec d) 2 μ, ∃ D : ℕ → Lp (Vec l →L[ℝ] Vec d) 2 μ,
      Tendsto Q atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 0) ∧
      (∀ n, (Q n : Vec l → Vec d) =ᵐ[μ] f n) ∧
      (∀ n, (D n : Vec l → (Vec l →L[ℝ] Vec d)) =ᵐ[μ] fderiv ℝ (f n)) := by
  let μ := (volume : Measure (Vec l)).restrict U
  let f (n : ℕ) (p : Vec l) := linkChartJet (A.param i) (u n).val 2 p I
  let R := lowerLinkSobolevCLM A (show 2 ≤ 3 by decide)
  have hR : Tendsto (fun n => R (z n)) atTop (𝓝 0) := by
    have h := (R.continuous.tendsto v).comp hz
    rwa [show R v = 0 from hv] at h
  have hu₂ (n : ℕ) : ThirdRep A 2 (R (z n)) (u n) := by
    intro t
    let t' : LinkJetIndex A 3 := ⟨⟨t.1.val, by have ht := t.1.isLt; omega⟩, t.2⟩
    change ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((z n).val t') p = weightedJetComponent A (u n) t' p
    exact hu n t'
  obtain ⟨T, hT⟩ := A.exists_fullChartCoordinateJetCLM hsphere
    (show 2 ≤ 2 by decide) i I K hK hKi
  obtain ⟨S, hS⟩ := A.exists_compactCoordinateJetDerivativeCLM hsphere
    (show 2 + 1 ≤ 3 by decide) i I K hK hKi
  obtain ⟨RQ, hRQ⟩ := third_openRestriction (E := Vec d) U K hUK
  obtain ⟨RD, hRD⟩ := third_openRestriction (E := Vec l →L[ℝ] Vec d) U K hUK
  -- Recover the order-two coordinates after restriction. The formula on
  -- represented jets identifies this composite with the coordinates of u n.
  let Q (n : ℕ) := RQ (T (R (z n)))
  let D (n : ℕ) := RD (S (z n))
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have hTlim : Tendsto (fun n => T (R (z n))) atTop
        (𝓝 (T (0 : LinkSobolev A 2))) :=
      (T.continuous.tendsto (0 : LinkSobolev A 2)).comp hR
    have h : Tendsto Q atTop (𝓝 (RQ (T (0 : LinkSobolev A 2)))) :=
      (RQ.continuous.tendsto (T (0 : LinkSobolev A 2))).comp hTlim
    simpa only [map_zero] using h
  have hQae (n : ℕ) : (Q n : Vec l → Vec d) =ᵐ[μ] f n :=
    (hRQ _).trans (third_ae_on_open hUK (hT (R (z n)) (u n) (hu₂ n)))
  have hDae (n : ℕ) : (D n : Vec l → (Vec l →L[ℝ] Vec d)) =ᵐ[μ] fderiv ℝ (f n) :=
    (hRD _).trans (third_ae_on_open hUK (hS (z n) (u n) (hu n)))
  let G := RD (S v)
  have hD : Tendsto D atTop (𝓝 G) := ((RD.comp S).continuous.tendsto v).comp hz
  have hm (n : ℕ) : MemLp (f n) 2 μ := by
    have hmem := Lp.memLp (Q n)
    rw [memLp_iff, ← eLpNorm_congr_ae (hQae n)]
    first
    | exact hmem
    | exact ⟨(Lp.aestronglyMeasurable (Q n)).congr (hQae n), hmem.2⟩
    | exact hmem.2
  have hd (n : ℕ) : MemLp (fderiv ℝ (f n)) 2 μ := by
    have hmem := Lp.memLp (D n)
    rw [memLp_iff, ← eLpNorm_congr_ae (hDae n)]
    first
    | exact hmem
    | exact ⟨(Lp.aestronglyMeasurable (D n)).congr (hDae n), hmem.2⟩
    | exact hmem.2
  have hmeq : (fun n => (hm n).toLp (f n)) = Q :=
    funext fun n => Lp.ext ((hm n).coeFn_toLp.trans (hQae n).symm)
  have hdeq : (fun n => (hd n).toLp (fderiv ℝ (f n))) = D :=
    funext fun n => Lp.ext ((hd n).coeFn_toLp.trans (hDae n).symm)
  have hf (n : ℕ) : ContDiffOn ℝ 1 (f n) U :=
    (A.contDiffOn_linkChartJet hsphere (u n) i 2 I 1).mono (hUK.trans hKi)
  have hG := eq_zero_of_local_L2_fderiv_limit U f hf hm hd G
    (hmeq.symm ▸ hQ) (hdeq.symm ▸ hD)
  exact ⟨Q, D, hQ, hG ▸ hD, hQae, hDae⟩

private theorem third_projection_contract {l d : ℕ} {Γ : Set (Vec d)}
    (x : Vec l → Γ) (p : Vec l) (w : Vec d) :
    ‖(sphericalNormalFiber Γ (x p)).starProjection w‖ ≤ ‖w‖ := by
  let S := sphericalNormalFiber Γ (x p)
  change ‖S.starProjection w‖ ≤ ‖w‖
  first
  | exact S.norm_starProjection_apply_le w
  | exact S.norm_starProjection_le w
  | rw [← Submodule.coe_orthogonalProjectionOnto_apply]
    change ‖S.orthogonalProjectionOnto w‖ ≤ ‖w‖
    first
    | exact S.norm_orthogonalProjectionOnto_apply_le w
    | exact S.norm_orthogonalProjectionOnto_le w
    | calc
        _ ≤ ‖S.orthogonalProjectionOnto‖ * ‖w‖ := S.orthogonalProjectionOnto.le_opNorm _
        _ ≤ 1 * ‖w‖ := by
          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
          first | exact S.norm_orthogonalProjectionOnto_le |
            exact S.norm_orthogonalProjectionOnto_le_one
        _ = _ := one_mul _

private theorem third_sum_bound {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (f : ι → E) (B : ℝ) (h : ∀ j, ‖f j‖ ≤ B) :
    ‖∑ j, f j‖ ≤ (Fintype.card ι : ℝ) * B := by
  calc
    _ ≤ ∑ j, ‖f j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun j _ => h j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

set_option maxHeartbeats 800000 in
private theorem third_chart_bound {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) p, p ∈ K →
      ∀ J : Fin 3 → Fin l,
        ‖linkChartJet (A.param i) u.val 3 p J‖ ≤
          (∑ I : Fin 2 → Fin l,
            ‖fderiv ℝ (fun q => linkChartJet (A.param i) u.val 2 q I) p‖) +
          C * (∑ I : Fin 2 → Fin l, ‖linkChartJet (A.param i) u.val 2 p I‖) := by
  classical
  let x := A.param i
  have hcoeff (j : Fin l × Fin l × Fin l) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ K,
        ‖linkChristoffel x p j.1 j.2.1 j.2.2‖ ≤ b := by
    let g (p : Vec l) := ‖linkChristoffel x p j.1 j.2.1 j.2.2‖
    have hg : ContinuousOn g K :=
      ((A.contDiffOn_linkChristoffel i j.1 j.2.1 j.2.2 0).continuousOn.norm).mono hKi
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    refine ⟨max b 0, le_max_right _ _, fun p hp => ?_⟩
    exact (hb (show g p ∈ g '' K from ⟨p, hp, rfl⟩)).trans (le_max_left _ _)
  choose b hb hbc using hcoeff
  let B : ℝ := ∑ j, b j
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hb j
  have hΓ (p : Vec l) (hp : p ∈ K) (r s t : Fin l) :
      ‖linkChristoffel x p r s t‖ ≤ B :=
    (hbc (r, s, t) p hp).trans
      (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ (r, s, t)))
  refine ⟨2 * (l : ℝ) * B, by positivity, ?_⟩
  intro u p hp J
  let Q (I : Fin 2 → Fin l) (q : Vec l) := linkChartJet x u.val 2 q I
  let V : ℝ := ∑ I, ‖Q I p‖
  let W : ℝ := ∑ I, ‖fderiv ℝ (Q I) p‖
  have hV (I : Fin 2 → Fin l) : ‖Q I p‖ ≤ V :=
    Finset.single_le_sum (fun j _ => norm_nonneg (Q j p)) (Finset.mem_univ I)
  have hW (I : Fin 2 → Fin l) : ‖fderiv ℝ (Q I) p‖ ≤ W :=
    Finset.single_le_sum (fun j _ => norm_nonneg (fderiv ℝ (Q j) p)) (Finset.mem_univ I)
  have hpartial (r : Fin l) (I : Fin 2 → Fin l) : ‖chartPartial r (Q I) p‖ ≤ W := by
    let e := EuclideanSpace.single r (1 : ℝ)
    have he : ‖e‖ = 1 := by
      simpa only [e, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one r
    change ‖fderiv ℝ (Q I) p e‖ ≤ W
    exact ((fderiv ℝ (Q I) p).le_opNorm e).trans (by rw [he, mul_one]; exact hW I)
  have hterm (r s t : Fin l) (I : Fin 2 → Fin l) :
      ‖linkChristoffel x p r s t • Q I p‖ ≤ B * V := by
    rw [norm_smul]
    exact mul_le_mul (hΓ p hp r s t) (hV I) (norm_nonneg _) hB
  change ‖linkChartJet x u.val 3 p J‖ ≤ W + (2 * (l : ℝ) * B) * V
  rw [linkChartJet]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (third_projection_contract (fun q => x q) p _).trans (hpartial _ _)
  · first
    | calc
        _ ≤ (Fintype.card (Fin 2) : ℝ) * ((Fintype.card (Fin l) : ℝ) * (B * V)) :=
          third_sum_bound _ _ fun _ => third_sum_bound _ _ fun _ => hterm _ _ _ _
        _ = _ := by simp only [Fintype.card_fin, Nat.cast_ofNat]; ring
    | calc
        _ ≤ (Fintype.card (Fin 2 × Fin l) : ℝ) * (B * V) :=
          third_sum_bound _ _ fun _ => hterm _ _ _ _
        _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
          Nat.cast_ofNat]; ring

private theorem third_continuous_det {X : Type*} [TopologicalSpace X] {l : ℕ}
    {p : X} (M : X → Matrix (Fin l) (Fin l) ℝ)
    (hM : ∀ a b, ContinuousAt (fun q => M q a b) p) :
    ContinuousAt (fun q => (M q).det) p := by
  classical
  have hd : Continuous (fun N : Matrix (Fin l) (Fin l) ℝ => N.det) := by
    simp only [Matrix.det_apply]
    fun_prop
  exact hd.continuousAt.comp
    (continuousAt_pi.mpr fun a => continuousAt_pi.mpr fun b => hM a b)

private theorem third_projected_coeff_continuous {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (r : Fin l) (s : Fin d) :
    ContinuousOn (fun p => projectedChartCoeff (A.param i) p r s) (A.param i).source := by
  classical
  intro p hp
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
    ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).fderiv_right
      (by norm_num)
  have hvec (a : Fin l) : ContinuousAt (linkChartVector x a) p := by
    change ContinuousAt (fun q =>
      fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single a 1)) p
    exact (hD.clm_apply contDiffAt_const).continuousAt
  have hg (a b : Fin l) : ContinuousAt (fun q => g q a b) p := (hvec a).inner (hvec b)
  have hdet : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric (i := i) hp).det_pos
  have hrecip : ContinuousAt (fun q => (g q).det⁻¹) p :=
    (third_continuous_det g hg).inv₀ hdet
  have hinv (a b : Fin l) : ContinuousAt (fun q => (g q)⁻¹ a b) p := by
    let row : Fin l → ℝ := Pi.single a 1
    have hentry (j k : Fin l) :
        ContinuousAt (fun q => ((g q).updateRow b row) j k) p := by
      by_cases hj : j = b
      · simpa [Matrix.updateRow, Function.update, hj] using
          (continuousAt_const : ContinuousAt (fun _ : Vec l => row k) p)
      · simpa [Matrix.updateRow, Function.update, hj, Ne.symm hj] using hg j k
    have hadj : ContinuousAt (fun q => (g q).adjugate a b) p := by
      simp only [Matrix.adjugate_apply]
      exact third_continuous_det (fun q => (g q).updateRow b row) hentry
    have heq (q : Vec l) : (g q)⁻¹ a b = (g q).det⁻¹ * (g q).adjugate a b := by
      change Ring.inverse (g q).det * (g q).adjugate a b =
        (g q).det⁻¹ * (g q).adjugate a b
      rw [Ring.inverse_eq_inv']
    rw [funext heq]
    exact hrecip.mul hadj
  let E : Vec d := EuclideanSpace.single s 1
  apply ContinuousAt.continuousWithinAt
  change ContinuousAt (fun q => ∑ j : Fin l, (g q)⁻¹ r j * ⟪linkChartVector x j q, E⟫_ℝ) p
  have hsum (F : Finset (Fin l)) :
      ContinuousAt (fun q => ∑ j ∈ F, (g q)⁻¹ r j * ⟪linkChartVector x j q, E⟫_ℝ) p := by
    induction F using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | insert j F hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((hinv r j).mul ((hvec j).inner continuousAt_const)).add ih
  exact hsum Finset.univ

private theorem third_weight_bound {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ K,
      |Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)| ≤ b := by
  let x := A.param i
  have hv (a : Fin l) : ContinuousOn (linkChartVector x a) K := by
    intro p hp
    have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
      ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds (hKi hp))).fderiv_right
        (by norm_num)
    exact (hD.clm_apply contDiffAt_const).continuousAt.continuousWithinAt
  have hg : ContinuousOn (linkChartMetric x) K :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => (hv a).inner (hv b)
  have hd : Continuous (fun M : Matrix (Fin l) (Fin l) ℝ => M.det) := by
    classical
    simp only [Matrix.det_apply]
    fun_prop
  have hw := (Real.continuous_sqrt.comp_continuousOn
    (Real.continuous_sqrt.comp_continuousOn (hd.comp_continuousOn hg))).abs
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hw).bddAbove
  exact ⟨max 0 M, le_max_left _ _, fun p hp =>
    (hM (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _)⟩

private theorem third_component_bound_of_sum_sq {ι κ : Type*}
    [Fintype ι] [Fintype κ] (a : ι) (F : ι → ℝ) (Q : κ → ℝ)
    {w N r : ℝ} (hN : 0 ≤ N) (hr : 0 ≤ r) (ha : 0 ≤ F a)
    (hw : w ≤ N) (hcompare : (∑ b, F b ^ 2) ≤ w * (∑ I, Q I ^ 2))
    (hQ : ∀ I, 0 ≤ Q I ∧ Q I ≤ r) :
    F a ≤ Real.sqrt (N * (Fintype.card κ : ℝ)) * r := by
  classical
  have hNm : 0 ≤ N * (Fintype.card κ : ℝ) := mul_nonneg hN (Nat.cast_nonneg _)
  have hQsum : 0 ≤ ∑ I, Q I ^ 2 := Finset.sum_nonneg fun I _ => sq_nonneg (Q I)
  have hq : (∑ I, Q I ^ 2) ≤ (Fintype.card κ : ℝ) * r ^ 2 := by
    calc
      (∑ I, Q I ^ 2) ≤ ∑ _ : κ, r ^ 2 :=
        Finset.sum_le_sum fun I _ => (sq_le_sq₀ (hQ I).1 hr).2 (hQ I).2
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  apply (sq_le_sq₀ ha (mul_nonneg (Real.sqrt_nonneg _) hr)).1
  calc
    F a ^ 2 ≤ ∑ b, F b ^ 2 :=
      Finset.single_le_sum (f := fun b => F b ^ 2)
        (fun b _ => sq_nonneg (F b)) (Finset.mem_univ a)
    _ ≤ w * (∑ I, Q I ^ 2) := hcompare
    _ ≤ N * (∑ I, Q I ^ 2) := mul_le_mul_of_nonneg_right hw hQsum
    _ ≤ N * ((Fintype.card κ : ℝ) * r ^ 2) :=
      mul_le_mul_of_nonneg_left hq hN
    _ = (Real.sqrt (N * (Fintype.card κ : ℝ)) * r) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNm, mul_assoc]

set_option maxHeartbeats 4800000 in
private theorem third_frame_bound {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (u : SmoothNormalSection A) p, p ∈ K →
      ∀ (a : Fin 3 → Fin d) (r : ℝ), 0 ≤ r →
        (∀ I : Fin 3 → Fin l, ‖linkChartJet (A.param i) u.val 3 p I‖ ≤ r) →
        ‖linkFrameJet (A.param i) u.val 3 a p‖ ≤ B * r := by
  obtain ⟨C, hC, hframe⟩ :=
    A.exists_norm_linkFrameJet_le_sum_chartJet_on_compact i K hK hKi 3
  let N : ℝ := Fintype.card (Fin 3 → Fin l)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨C * N, mul_nonneg hC hN, ?_⟩
  intro u p hp a r _ hchart
  let coordinateSum : ℝ :=
    ∑ I : Fin 3 → Fin l, ‖linkChartJet (A.param i) u.val 3 p I‖
  have hframep : ‖linkFrameJet (A.param i) u.val 3 a p‖ ≤ C * coordinateSum :=
    hframe u p hp a
  have hsum : coordinateSum ≤ N * r := by
    have hcompare : coordinateSum ≤ ∑ _ : Fin 3 → Fin l, r := by
      dsimp only [coordinateSum]
      exact Finset.sum_le_sum fun I _ => hchart I
    have hcount : (∑ _ : Fin 3 → Fin l, r) = N * r := by
      simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact hcompare.trans_eq hcount
  calc
    ‖linkFrameJet (A.param i) u.val 3 a p‖ ≤ C * coordinateSum := hframep
    _ ≤ C * (N * r) := mul_le_mul_of_nonneg_left hsum hC
    _ = (C * N) * r := (mul_assoc C N r).symm

set_option maxHeartbeats 1600000 in
private theorem third_component_zero_on_open {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkSobolev A 3) (hv : lowerLinkSobolevCLM A (show 2 ≤ 3 by decide) v = 0)
    (z : ℕ → LinkSobolev A 3) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → SmoothNormalSection A) (hu : ∀ n, ThirdRep A 3 (z n) (u n))
    (i : Fin A.count) (a : Fin 3 → Fin d) (U : Opens (Vec l)) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) (hUK : (U : Set (Vec l)) ⊆ K) :
    ∀ᵐ p ∂((volume : Measure (Vec l)).restrict U),
      (v.val ⟨⟨3, by decide⟩, i, a⟩) p = 0 := by
  classical
  let μ := (volume : Measure (Vec l)).restrict U
  let x := A.param i
  choose Q D hQ hD hQae hDae using fun I : Fin 2 → Fin l =>
    third_coordinate_limits A hsphere v hv z hz u hu i I U K hK hKi hUK
  let V (n : ℕ) : Lp ℝ 2 μ := ∑ I, third_normLp (Q I n)
  let W (n : ℕ) : Lp ℝ 2 μ := ∑ I, third_normLp (D I n)
  have hV : Tendsto V atTop (𝓝 0) := third_sum_normLp_tendsto_zero Finset.univ Q hQ
  have hW : Tendsto W atTop (𝓝 0) := third_sum_normLp_tendsto_zero Finset.univ D hD
  have hVae (n : ℕ) : ∀ᵐ p ∂μ,
      V n p = ∑ I : Fin 2 → Fin l, ‖linkChartJet x (u n).val 2 p I‖ := by
    filter_upwards [third_sum_normLp_ae Finset.univ (fun I => Q I n),
      ae_all_iff.mpr (fun I => hQae I n)] with p hp hIp
    exact hp.trans (Finset.sum_congr rfl fun I _ => congrArg norm (hIp I))
  have hWae (n : ℕ) : ∀ᵐ p ∂μ,
      W n p = ∑ I : Fin 2 → Fin l,
        ‖fderiv ℝ (fun q => linkChartJet x (u n).val 2 q I) p‖ := by
    filter_upwards [third_sum_normLp_ae Finset.univ (fun I => D I n),
      ae_all_iff.mpr (fun I => hDae I n)] with p hp hIp
    exact hp.trans (Finset.sum_congr rfl fun I _ => congrArg norm (hIp I))
  obtain ⟨C, hC, hchart⟩ := third_chart_bound A i K hK hKi
  obtain ⟨B, hB, hframe⟩ := third_frame_bound A i K hK hKi
  let weight (p : Vec l) : ℝ := Real.sqrt (Real.sqrt (linkChartMetric x p).det)
  obtain ⟨b, hb, hweight⟩ := third_weight_bound A i K hK hKi
  let G (n : ℕ) : Lp ℝ 2 μ := W n + C • V n
  let F (n : ℕ) : Lp ℝ 2 μ := (b * B) • G n
  have hCconst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hG : Tendsto G atTop (𝓝 0) := by
    simpa only [smul_zero, add_zero] using hW.add (hCconst.smul hV)
  have hscaleConst : Tendsto (fun _ : ℕ => b * B) atTop (𝓝 (b * B)) :=
    tendsto_const_nhds
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [smul_zero] using hscaleConst.smul hG
  let t : LinkJetIndex A 3 := ⟨⟨3, by decide⟩, i, a⟩
  let R := LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 U
  let L : LinkJetL2 A 3 →L[ℝ] Lp (Vec d) 2 μ :=
    R.comp (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun _ : LinkJetIndex A 3 => Lp (Vec d) 2 volume) t)
  have hbound (n : ℕ) : ∀ᵐ p ∂μ, ‖L (z n).val p‖ ≤ ‖F n p‖ := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) ((z n).val t),
      ae_restrict_of_ae (hu n t), ae_restrict_mem (μ := (volume : Measure (Vec l)))
        U.isOpen.measurableSet, hVae n, hWae n, Lp.coeFn_add (W n) (C • V n),
      Lp.coeFn_smul C (V n), Lp.coeFn_smul (b * B) (G n)]
      with p hR hjet hp hVp hWp hadd hsmul hscale
    change (G n) p = W n p + (C • V n) p at hadd
    change (C • V n) p = C * V n p at hsmul
    change F n p = (b * B) * G n p at hscale
    have hpK := hUK hp
    let r := (∑ I : Fin 2 → Fin l,
      ‖fderiv ℝ (fun q => linkChartJet x (u n).val 2 q I) p‖) +
      C * (∑ I : Fin 2 → Fin l, ‖linkChartJet x (u n).val 2 p I‖)
    have hr : 0 ≤ r := add_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hFp : F n p = (b * B) * r := by rw [hscale, hadd, hsmul, hVp, hWp]
    change ‖R ((z n).val t) p‖ ≤ ‖F n p‖
    rw [hR, hjet, hFp, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hb hB) hr)]
    change ‖(A.integrationCell i).indicator
      (fun q => weight q • linkFrameJet x (u n).val 3 a q) p‖ ≤ _
    by_cases hcell : p ∈ A.integrationCell i
    · have hweightp : |weight p| ≤ b := hweight p hpK
      have hframep : ‖linkFrameJet x (u n).val 3 a p‖ ≤ B * r :=
        hframe (u n) p hpK a r hr (hchart (u n) p hpK)
      rw [Set.indicator_of_mem hcell, norm_smul, Real.norm_eq_abs]
      calc
        |weight p| * ‖linkFrameJet x (u n).val 3 a p‖ ≤ b * (B * r) :=
          mul_le_mul hweightp hframep (norm_nonneg _) hb
        _ = (b * B) * r := (mul_assoc b B r).symm
    · rw [Set.indicator_of_notMem hcell, norm_zero]
      exact mul_nonneg (mul_nonneg hb hB) hr
  have hzero : Tendsto (fun n => L (z n).val) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => third_lp_norm_mono _ _ (hbound n)) (tendsto_zero_iff_norm_tendsto_zero.mp hF)
  have hcont : Continuous (fun w : LinkSobolev A 3 => L w.val) :=
    L.continuous.comp continuous_subtype_val
  have hL : L v.val = 0 := tendsto_nhds_unique ((hcont.tendsto v).comp hz) hzero
  have hRv : R (v.val t) = 0 := hL
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) (v.val t),
    Lp.coeFn_zero (Vec d) (2 : ℝ≥0∞) μ] with p hp hzero
  change R (v.val t) p = (v.val t) p at hp
  rw [hRv] at hp
  exact hp.symm.trans hzero

private theorem third_compact_cover {l : ℕ} (S : Set (Vec l)) (hS : IsOpen S) :
    ∃ K : ℕ → Set (Vec l), (∀ n, IsCompact (K n)) ∧
      (∀ n, K n ⊆ S) ∧ ∀ p ∈ S, ∃ n, p ∈ K n := by
  let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let K (n : ℕ) : Set (Vec l) := Metric.closedBall 0 n ∩ (⋃ q ∈ Sᶜ, Metric.ball q (r n))ᶜ
  refine ⟨K, ?_, ?_, ?_⟩
  · intro n
    have ho : IsOpen (⋃ q ∈ Sᶜ, Metric.ball q (r n)) :=
      isOpen_iUnion fun q => isOpen_iUnion fun _ => Metric.isOpen_ball
    exact (isCompact_closedBall (0 : Vec l) n).of_isClosed_subset
      (Metric.isClosed_closedBall.inter ho.isClosed_compl) Set.inter_subset_left
  · intro n p hp
    by_contra h
    exact hp.2 (Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr
      ⟨h, Metric.mem_ball_self (hr n)⟩⟩)
  · intro p hp
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hS p hp
    obtain ⟨n, hn⟩ := exists_nat_gt (max ‖p‖ (1 / ε))
    have hnε := (div_lt_iff₀ hε).mp ((le_max_right ‖p‖ (1 / ε)).trans_lt hn)
    have hrad : r n < ε := by
      apply (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr
      linarith only [hnε, hε]
    refine ⟨n, ⟨Metric.mem_closedBall.mpr ?_, ?_⟩⟩
    · rw [dist_zero_right]
      exact ((le_max_left ‖p‖ (1 / ε)).trans_lt hn).le
    · intro hnmem
      obtain ⟨q, hq⟩ := Set.mem_iUnion.mp hnmem
      obtain ⟨hqS, hpq⟩ := Set.mem_iUnion.mp hq
      have hdist := (Metric.mem_ball.mp hpq).trans hrad
      exact hqS (hball (Metric.mem_ball.mpr (by simpa only [dist_comm q p] using hdist)))

set_option maxHeartbeats 1000000 in
private theorem third_component_zero {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkSobolev A 3) (hv : lowerLinkSobolevCLM A (show 2 ≤ 3 by decide) v = 0)
    (z : ℕ → LinkSobolev A 3) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → SmoothNormalSection A) (hu : ∀ n, ThirdRep A 3 (z n) (u n))
    (i : Fin A.count) (a : Fin 3 → Fin d) :
    v.val ⟨⟨3, by decide⟩, i, a⟩ = 0 := by
  classical
  let t : LinkJetIndex A 3 := ⟨⟨3, by decide⟩, i, a⟩
  let S := (A.param i).source
  have hS : IsOpen S := (A.param i).open_source
  obtain ⟨K, hK, hKi, hcover⟩ := third_compact_cover S hS
  have hlocal (n : ℕ) : ∀ᵐ p ∂(volume : Measure (Vec l)), p ∈ K n → (v.val t) p = 0 := by
    have hball (c : K n) : ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall (c : Vec l) ε ⊆ S := by
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hS c (hKi n c.property)
      exact ⟨δ / 2, half_pos hδ, fun p hp =>
        hsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt (half_lt_self hδ)))⟩
    choose ε hε hsub using hball
    let O (c : K n) := Metric.ball (c : Vec l) (ε c)
    have hcov : K n ⊆ ⋃ c, O c := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hε ⟨p, hp⟩)⟩
    obtain ⟨s, hs⟩ := (hK n).elim_finite_subcover O (fun _ => Metric.isOpen_ball) hcov
    have hball_ae (c : ↥s) : ∀ᵐ p ∂(volume : Measure (Vec l)),
        p ∈ O c.val → (v.val t) p = 0 := by
      let U : Opens (Vec l) := ⟨O c.val, Metric.isOpen_ball⟩
      let H := Metric.closedBall (c.val : Vec l) (ε c.val)
      exact (ae_restrict_iff' U.isOpen.measurableSet).mp
        (third_component_zero_on_open A hsphere v hv z hz u hu i a U H
          (isCompact_closedBall _ _) (hsub c.val) Metric.ball_subset_closedBall)
    filter_upwards [ae_all_iff.mpr hball_ae] with p hp hpK
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hs hpK)
    obtain ⟨hcs, hpc⟩ := Set.mem_iUnion.mp hc
    exact hp ⟨c, hcs⟩ hpc
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hlocal, ae_eq_zero_off_integrationCell_linkSobolev A v t,
    Lp.coeFn_zero (Vec d) (2 : ℝ≥0∞) (volume : Measure (Vec l))]
    with p hp hout hzero
  rw [hzero]
  by_cases hcell : p ∈ A.integrationCell i
  · have hsource : p ∈ S := by
      change p ∈ (A.param i).source
      simp only [LinkAtlas.integrationCell, Set.mem_inter_iff, Set.mem_diff,
        Set.mem_setOf_eq, Set.mem_preimage] at hcell
      tauto
    obtain ⟨n, hn⟩ := hcover p hsource
    exact hp n hn
  · exact hout hcell

/-- On a spherical link, the third-order Sobolev jet is determined by its restriction through order two. -/
theorem lowerLinkSobolevCLM_two_three_injective {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    Function.Injective (lowerLinkSobolevCLM A (show 2 ≤ 3 by decide)) := by
  classical
  let R := lowerLinkSobolevCLM A (show 2 ≤ 3 by decide)
  apply R.toLinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hvR : R v = 0 := LinearMap.mem_ker.mp hv
  have hvcl : v.val ∈ closure (smoothLinkJets A 3) := by
    have h : v.val ∈ closure
        ((Submodule.span ℝ (smoothLinkJets A 3) : Submodule ℝ (LinkJetL2 A 3)) :
          Set (LinkJetL2 A 3)) := v.property
    rwa [span_smoothLinkJets_eq A hsphere 3] at h
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.mp hvcl
  let z (n : ℕ) : LinkSobolev A 3 :=
    ⟨y n, subset_closure (Submodule.subset_span (hy n))⟩
  let u (n : ℕ) : SmoothNormalSection A := Classical.choose (hy n)
  have hu (n : ℕ) : ThirdRep A 3 (z n) (u n) := Classical.choose_spec (hy n)
  have hz : Tendsto z atTop (𝓝 v) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hylim ε hε
    exact ⟨N, fun n hn => hN n hn⟩
  have hvval : v.val = 0 := by
    ext t : 1
    rcases t with ⟨⟨j, hj⟩, i, a⟩
    rw [PiLp.zero_apply]
    by_cases hj₃ : j = 3
    · subst j
      exact third_component_zero A hsphere v hvR z hz u hu i a
    · let t₂ : LinkJetIndex A 2 := ⟨⟨j, by omega⟩, i, a⟩
      have h := congrArg (fun w : LinkSobolev A 2 => w.val t₂) hvR
      change v.val ⟨⟨j, hj⟩, i, a⟩ = (0 : LinkJetL2 A 2) t₂ at h
      simpa only [PiLp.zero_apply] using h
  have hvzero : v = 0 := Subtype.ext hvval
  rw [hvzero]
  exact (⊥ : Submodule ℝ (LinkSobolev A 3)).zero_mem

end

end Schauder
