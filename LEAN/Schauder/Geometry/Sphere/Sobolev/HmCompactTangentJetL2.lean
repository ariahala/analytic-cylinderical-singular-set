import Schauder.Geometry.Sphere.Sobolev.HmAllOrderTangentFrameJets
import Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2

/-! The completed tangent jet norm controls coordinate jets on compact chart pieces. -/

namespace Schauder

open MeasureTheory Bundle
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal

open private continuousOn_compactJet_density integrableOn_compactJet_continuous
  integral_compactJet_cells from Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2

noncomputable section

theorem LinkAtlas.hmChartJet_eq_sum_hmTangentFrameJet
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (p : Vec 2) (hp : p ∈ (A.param i).source)
    (u : hmSphere → Vec 3) (j : ℕ) (I : Fin j → Fin 2) :
    hmChartJet (A.param i) u j p I =
      ∑ a : Fin j → Fin 3,
        (∏ b : Fin j, ⟪linkChartVector (A.param i) (I b) p,
          (EuclideanSpace.single (a b) 1 : Vec 3)⟫_ℝ) •
          hmTangentFrameJet (A.param i) u j a p := by
  classical
  let x : Vec 2 → hmSphere := A.param i
  let g := linkChartMetric x p
  let X (v : Fin 2) := linkChartVector x v p
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let C (v : Fin 2) (a : Fin 3) := ⟪X v, (EuclideanSpace.single a 1 : Vec 3)⟫_ℝ
  have hGram (v w : Fin 2) : ∑ a : Fin 3, C v a * C w a = g w v := by
    calc
      _ = ∑ a : Fin 3, ⟪X w, e a⟫_ℝ * ⟪e a, X v⟫_ℝ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [C, e, EuclideanSpace.basisFun_apply]
        rw [real_inner_comm (EuclideanSpace.single a 1 : Vec 3) (X v)]
        exact mul_comm _ _
      _ = g w v := e.sum_inner_mul_inner (X w) (X v)
  have hcancel : g⁻¹ * g = 1 :=
    Matrix.nonsing_inv_mul g (ne_of_gt (A.posDef_chartMetric hp).det_pos).isUnit
  have hslot (c v : Fin 2) :
      ∑ a : Fin 3, C v a * projectedChartCoeff x p c a =
        if c = v then 1 else 0 := by
    calc
      _ = ∑ a : Fin 3, ∑ w : Fin 2, g⁻¹ c w * (C v a * C w a) := by
        change (∑ a : Fin 3, C v a * ∑ w : Fin 2, g⁻¹ c w * C w a) = _
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        exact Finset.sum_congr rfl fun w _ => mul_left_comm _ _ _
      _ = ∑ w : Fin 2, ∑ a : Fin 3, g⁻¹ c w * (C v a * C w a) := Finset.sum_comm
      _ = (g⁻¹ * g) c v := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.mul_sum, hGram]
      _ = _ := by rw [hcancel, Matrix.one_apply]
  let Q (a : Fin j → Fin 3) := ∏ b : Fin j, C (I b) (a b)
  let P (J : Fin j → Fin 2) (a : Fin j → Fin 3) :=
    ∏ b : Fin j, projectedChartCoeff x p (J b) (a b)
  have hfactor (J : Fin j → Fin 2) :
      ∑ a : Fin j → Fin 3, Q a * P J a =
        ∏ b : Fin j, (if J b = I b then (1 : ℝ) else 0) := by
    have hprod := Fintype.prod_sum fun (b : Fin j) (a : Fin 3) =>
      C (I b) a * projectedChartCoeff x p (J b) a
    simp only [Q, P, ← Finset.prod_mul_distrib]
    rw [← hprod]
    exact Finset.prod_congr rfl fun b _ => hslot (J b) (I b)
  have hdelta (J : Fin j → Fin 2) :
      (∏ b : Fin j, (if J b = I b then (1 : ℝ) else 0)) =
        if J = I then 1 else 0 := by
    by_cases h : J = I
    · subst J
      simp
    · have hne : ∃ b : Fin j, J b ≠ I b := by
        by_contra! heq
        exact h (funext heq)
      obtain ⟨b, hb⟩ := hne
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (if_neg hb)
  let V (J : Fin j → Fin 2) := hmChartJet x u j p J
  change V I = ∑ a : Fin j → Fin 3, Q a • (∑ J : Fin j → Fin 2, P J a • V J)
  symm
  calc
    _ = ∑ a : Fin j → Fin 3, ∑ J : Fin j → Fin 2, (Q a * P J a) • V J := by
      simp only [Finset.smul_sum, smul_smul]
    _ = ∑ J : Fin j → Fin 2, (∑ a : Fin j → Fin 3, Q a * P J a) • V J := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_smul]
    _ = ∑ J : Fin j → Fin 2, (if J = I then (1 : ℝ) else 0) • V J := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hfactor, hdelta]
    _ = (if I = I then (1 : ℝ) else 0) • V I := by
      refine Finset.sum_eq_single_of_mem
        (f := fun J : Fin j → Fin 2 => (if J = I then (1 : ℝ) else 0) • V J)
        I (Finset.mem_univ I) ?_
      intro J _ hJI
      rw [if_neg hJI, zero_smul]
    _ = V I := by rw [if_pos rfl, one_smul]

private theorem norm_hmChartJet_le_frameNorm
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (i : Fin A.count) (p : (A.param i).source) (j : ℕ) (I : Fin j → Fin 2) :
    ‖hmChartJet (A.param i) u j p.val I‖ ≤
      (∏ b : Fin j, ‖linkChartVector (A.param i) (I b) p.val‖) *
        Real.sqrt (∑ a : Fin j → Fin 3, ‖hmTangentFrameJet (A.param i) u j a p.val‖ ^ 2) := by
  classical
  let X (b : Fin j) := linkChartVector (A.param i) (I b) p.val
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let C (b : Fin j) (a : Fin 3) :=
    ⟪X b, (EuclideanSpace.single a 1 : Vec 3)⟫_ℝ
  let Q (a : Fin j → Fin 3) := ∏ b : Fin j, C b (a b)
  let V (a : Fin j → Fin 3) := hmTangentFrameJet (A.param i) u j a p.val
  have hslot (b : Fin j) : (∑ a : Fin 3, (C b a) ^ 2) = ‖X b‖ ^ 2 := by
    calc
      _ = ∑ a : Fin 3, ⟪X b, e a⟫_ℝ * ⟪e a, X b⟫_ℝ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [C, e, EuclideanSpace.basisFun_apply, pow_two]
        rw [real_inner_comm (EuclideanSpace.single a 1 : Vec 3) (X b)]
      _ = ⟪X b, X b⟫_ℝ := e.sum_inner_mul_inner (X b) (X b)
      _ = _ := real_inner_self_eq_norm_sq _
  have hcoeff : (∑ a : Fin j → Fin 3, |Q a| ^ 2) =
      (∏ b : Fin j, ‖X b‖) ^ 2 := by
    calc
      _ = ∑ a : Fin j → Fin 3, ∏ b : Fin j, (C b (a b)) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [sq_abs]
        simp only [Q, pow_two, ← Finset.prod_mul_distrib]
      _ = ∏ b : Fin j, ∑ a : Fin 3, (C b a) ^ 2 :=
        (Fintype.prod_sum fun (b : Fin j) (a : Fin 3) => (C b a) ^ 2).symm
      _ = _ := by
        simp only [hslot]
        simp only [pow_two, ← Finset.prod_mul_distrib]
  have hprod : 0 ≤ ∏ b : Fin j, ‖X b‖ :=
    Finset.prod_nonneg fun b _ => norm_nonneg (X b)
  have hsum : 0 ≤ ∑ a : Fin j → Fin 3, |Q a| * ‖V a‖ :=
    Finset.sum_nonneg fun a _ => mul_nonneg (abs_nonneg (Q a)) (norm_nonneg (V a))
  rw [A.hmChartJet_eq_sum_hmTangentFrameJet i p.val p.property u j I]
  change ‖∑ a : Fin j → Fin 3, Q a • V a‖ ≤
    (∏ b : Fin j, ‖X b‖) * Real.sqrt (∑ a : Fin j → Fin 3, ‖V a‖ ^ 2)
  calc
    _ ≤ ∑ a : Fin j → Fin 3, ‖Q a • V a‖ := norm_sum_le _ _
    _ = ∑ a : Fin j → Fin 3, |Q a| * ‖V a‖ := by
      simp only [norm_smul, Real.norm_eq_abs]
    _ = Real.sqrt ((∑ a : Fin j → Fin 3, |Q a| * ‖V a‖) ^ 2) :=
      (Real.sqrt_sq hsum).symm
    _ ≤ Real.sqrt ((∑ a : Fin j → Fin 3, |Q a| ^ 2) *
        (∑ a : Fin j → Fin 3, ‖V a‖ ^ 2)) :=
      Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    _ = _ := by rw [hcoeff, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hprod]

private theorem exists_norm_hmChartJet_le_frameNorm_on_compact
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (j : ℕ) (K : Set (Vec 2))
    (hK : IsCompact K) (hKsource : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : hmSphere → Vec 3) (p : Vec 2), p ∈ K →
      ∀ I : Fin j → Fin 2,
        ‖hmChartJet (A.param i) u j p I‖ ≤
          C * Real.sqrt (∑ a : (Fin j → Fin 3),
            ‖hmTangentFrameJet (A.param i) u j a p‖ ^ 2) := by
  let f (p : Vec 2) := ((A.param i) p).val
  have hcont (v : Fin 2) :
      ContinuousOn (fun p => linkChartVector (A.param i) v p) K := by
    intro p hp
    have hf : ContDiffAt ℝ 1 f p :=
      (A.smooth_param i 1).contDiffAt
        ((A.param i).open_source.mem_nhds (hKsource hp))
    have hD : ContinuousAt (fderiv ℝ f) p := hf.continuousAt_fderiv (by norm_num)
    change ContinuousWithinAt
      (fun q => fderiv ℝ f q (EuclideanSpace.single v 1)) K p
    exact (hD.clm_apply continuousAt_const).continuousWithinAt
  have hbdd (v : Fin 2) :
      BddAbove ((fun p => ‖linkChartVector (A.param i) v p‖) '' K) :=
    (hK.image_of_continuousOn (hcont v).norm).bddAbove
  choose M hM using hbdd
  let B : ℝ := 1 + ∑ v : Fin 2, |M v|
  have hsum : 0 ≤ ∑ v : Fin 2, |M v| :=
    Finset.sum_nonneg fun v _ => abs_nonneg (M v)
  have hB : 1 ≤ B := by
    dsimp only [B]
    linarith only [hsum]
  have hvec (p : Vec 2) (hp : p ∈ K) (v : Fin 2) :
      ‖linkChartVector (A.param i) v p‖ ≤ B := by
    calc
      _ ≤ M v := hM v (Set.mem_image_of_mem _ hp)
      _ ≤ |M v| := le_abs_self _
      _ ≤ ∑ w : Fin 2, |M w| :=
        Finset.single_le_sum (fun w _ => abs_nonneg (M w)) (Finset.mem_univ v)
      _ ≤ B := by
        dsimp only [B]
        linarith
  refine ⟨B ^ j, pow_nonneg (zero_le_one.trans hB) _, ?_⟩
  intro u p hp I
  have hprod :
      (∏ b : Fin j, ‖linkChartVector (A.param i) (I b) p‖) ≤ B ^ j := by
    calc
      _ ≤ ∏ _b : Fin j, B :=
        Finset.prod_le_prod₀ (fun b _ => norm_nonneg _) (fun b _ => hvec p hp (I b))
      _ = B ^ j := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (norm_hmChartJet_le_frameNorm A u i ⟨p, hKsource hp⟩ j I).trans
    (mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg _))

set_option maxHeartbeats 800000 in
/-- A single frame component on the full compact chart piece is controlled by
its weighted representatives on the disjoint cells. -/
private theorem hm_compact_frame_energy {s : ℕ} (A : LinkAtlas 2 hmSphere)
    (k : Fin (s + 1)) (i : Fin A.count) (K : Set (Vec 2))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) (m : ℝ)
    (hmK : ∀ p ∈ K, m ≤ Real.sqrt (linkChartMetric (A.param i) p).det)
    (u : hmSphere → Vec 3) (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u ((A.param i) p)) (A.param i).source)
    (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet A u t p)
    (a : Fin k.val → Fin 3) :
    Integrable (fun p => ‖hmTangentFrameJet (A.param i) u k.val a p‖ ^ 2)
      ((volume : Measure (Vec 2)).restrict K) ∧
    m * (∫ p in K, ‖hmTangentFrameJet (A.param i) u k.val a p‖ ^ 2) ≤
      ∑ b : Fin A.count, ‖v (⟨k, b, a⟩ : LinkJetIndex A s)‖ ^ 2 := by
  classical
  obtain ⟨F, hFcont, hF⟩ := A.exists_continuous_hmTangentFrameJet u htan hsmooth k.val a
  let x := A.param i
  let f (θ : hmSphere) : ℝ := ‖F θ‖ ^ 2
  let D (p : Vec 2) : ℝ := Real.sqrt (linkChartMetric x p).det
  let g (p : Vec 2) : ℝ := ‖hmTangentFrameJet x u k.val a p‖ ^ 2
  let μ : Measure (Vec 2) := volume
  have hf : Continuous f := hFcont.norm.pow 2
  have hf₀ (θ : hmSphere) : 0 ≤ f θ := sq_nonneg _
  have hx : ContinuousOn x x.source := fun p hp => (x.continuousAt hp).continuousWithinAt
  have hfx : ContinuousOn (fun p => f (x p)) K := (hf.comp_continuousOn hx).mono hKi
  have hgK (p : Vec 2) (hp : p ∈ K) : f (x p) = g p := by
    simp only [f, g, x, hF i p (hKi hp)]
  have hg : ContinuousOn g K := by
    apply hfx.congr
    intro p hp
    exact (hgK p hp).symm
  have hgi : Integrable g (μ.restrict K) := integrableOn_compactJet_continuous hK hg
  have hD : ContinuousOn D K := (continuousOn_compactJet_density A i).mono hKi
  have hDi : Integrable (fun p => D p * f (x p)) (μ.restrict K) :=
    integrableOn_compactJet_continuous hK (hD.mul hfx)
  let : CompactSpace hmSphere := isCompact_iff_compactSpace.mp A.compact_link
  letI := A.chartedSpace
  letI := A.isManifold
  let : Bundle.RiemannianBundle (fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec 2)) (n := ∞) (F := Vec 2)
    (V := fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ)
  let : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere)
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
          hmTangentFrameJet (A.param b) u k.val a q) p‖ ^ 2 = _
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
theorem LinkAtlas.exists_eLpNorm_hmChartJet_le_on_compact
    {s j : ℕ} (A : LinkAtlas 2 hmSphere) (hj : j ≤ s)
    (i : Fin A.count) (K : Set (Vec 2)) (hK : IsCompact K)
    (hKi : K ⊆ (A.param i).source) (I : Fin j → Fin 2) :
    ∃ C : ℝ≥0, ∀ (u : hmSphere → Vec 3), (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) →
      (∀ (i : Fin A.count) (m : ℕ),
        ContDiffOn ℝ m (fun p => u ((A.param i) p)) (A.param i).source) →
      ∀ (v : LinkJetL2 A s),
      (∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet A u t p) →
      eLpNorm (fun p => hmChartJet (A.param i) u j p I) 2
          ((volume : Measure (Vec 2)).restrict K) ≤
        (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  classical
  by_cases hK₀ : K = ∅
  · subst K
    exact ⟨0, fun _ _ _ => by simp⟩
  have hne : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hK₀
  let D (p : Vec 2) := Real.sqrt (linkChartMetric (A.param i) p).det
  have hD : ContinuousOn D K := (continuousOn_compactJet_density A i).mono hKi
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hD
  let m := D p₀
  have hm : 0 < m := Real.sqrt_pos.mpr (A.posDef_chartMetric (hKi hp₀)).det_pos
  have hmK (p : Vec 2) (hp : p ∈ K) : m ≤ D p := hmin hp
  obtain ⟨B, hB, hbound⟩ :=
    exists_norm_hmChartJet_le_frameNorm_on_compact A i j K hK hKi
  let C : ℝ≥0 := ⟨Real.sqrt (B ^ 2 / m), Real.sqrt_nonneg _⟩
  refine ⟨C, ?_⟩
  intro u htan hsmooth v hv
  let k : Fin (s + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let μ : Measure (Vec 2) := volume
  let Q (p : Vec 2) := hmChartJet (A.param i) u j p I
  let G (a : Fin j → Fin 3) (p : Vec 2) :=
    ‖hmTangentFrameJet (A.param i) u j a p‖ ^ 2
  let t (b : (Fin j → Fin 3) × Fin A.count) : LinkJetIndex A s := ⟨k, b.2, b.1⟩
  have hframe (a : Fin j → Fin 3) :
      Integrable (G a) (μ.restrict K) ∧
        m * (∫ p in K, G a p ∂μ) ≤ ∑ b : Fin A.count, ‖v (t (a, b))‖ ^ 2 :=
    hm_compact_frame_energy A k i K hK hKi m hmK u htan hsmooth v hv a
  have ht : Function.Injective t := by
    intro b c h
    have he : (⟨k, (b.2, b.1)⟩ : LinkJetIndex A s) = ⟨k, (c.2, c.1)⟩ := h
    have hp : (b.2, b.1) = (c.2, c.1) := eq_of_heq (Sigma.mk.inj_iff.mp he).2
    exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)
  let E (q : LinkJetIndex A s) := ‖v q‖ ^ 2
  have hnorm : ‖v‖ ^ 2 = ∑ q, E q := PiLp.norm_sq_eq_of_L2 _ v
  have hsum : (∑ a : Fin j → Fin 3, ∫ p in K, G a p ∂μ) ≤ ‖v‖ ^ 2 / m := by
    apply (le_div_iff₀ hm).2
    rw [mul_comm _ m, Finset.mul_sum]
    calc
      (∑ a : Fin j → Fin 3, m * (∫ p in K, G a p ∂μ)) ≤
          ∑ a : Fin j → Fin 3, ∑ b : Fin A.count, E (t (a, b)) :=
        Finset.sum_le_sum fun a _ => (hframe a).2
      _ = ∑ b : (Fin j → Fin 3) × Fin A.count, E (t b) := by
        rw [Fintype.sum_prod_type]
      _ = ∑ q ∈ Finset.univ.image t, E q :=
        (Finset.sum_image (fun b _ c _ h => ht h)).symm
      _ ≤ ∑ q, E q :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun q _ _ => sq_nonneg ‖v q‖)
      _ = ‖v‖ ^ 2 := hnorm.symm
  have hQi : Integrable (fun p => ‖Q p‖ ^ 2) (μ.restrict K) :=
    integrableOn_compactJet_continuous hK
      (((A.contDiffOn_hmChartJet u hsmooth i j 0 I).continuousOn.mono hKi).norm.pow 2)
  have hGi : Integrable (fun p => ∑ a : Fin j → Fin 3, G a p) (μ.restrict K) := by
    exact integrable_finsetSum Finset.univ (fun a _ => (hframe a).1)
  have hGintegral :
      (∫ p in K, ∑ a : Fin j → Fin 3, G a p ∂μ) =
        ∑ a : Fin j → Fin 3, ∫ p in K, G a p ∂μ := by
    exact integral_finsetSum Finset.univ (fun a _ => (hframe a).1)
  have henergy : (∫ p in K, ‖Q p‖ ^ 2 ∂μ) ≤ ((C : ℝ) * ‖v‖) ^ 2 := by
    calc
      (∫ p in K, ‖Q p‖ ^ 2 ∂μ) ≤
          ∫ p in K, B ^ 2 * (∑ a : Fin j → Fin 3, G a p) ∂μ := by
        refine integral_mono_ae hQi (hGi.const_mul (B ^ 2)) ?_
        filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with p hp
        have hle : ‖Q p‖ ≤ B * Real.sqrt (∑ a : Fin j → Fin 3, G a p) :=
          hbound u p hp I
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
        rwa [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg
          ‖hmTangentFrameJet (A.param i) u j a p‖)] at hsq
      _ = B ^ 2 * (∑ a : Fin j → Fin 3, ∫ p in K, G a p ∂μ) := by
        rw [integral_const_mul, hGintegral]
      _ ≤ B ^ 2 * (‖v‖ ^ 2 / m) := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
      _ = ((C : ℝ) * ‖v‖) ^ 2 := by
        change _ = (Real.sqrt (B ^ 2 / m) * ‖v‖) ^ 2
        rw [mul_pow, Real.sq_sqrt (div_nonneg (sq_nonneg _) hm.le)]
        simp only [div_eq_mul_inv]
        ring
  change eLpNorm Q 2 (μ.restrict K) ≤ _
  have htwo : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpow (p : Vec 2) : ‖Q p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖Q p‖ ^ 2) := by
    have hn : ENNReal.ofReal ‖Q p‖ = ‖Q p‖ₑ := ofReal_norm _
    calc
      ‖Q p‖ₑ ^ (2 : ℝ) = ‖Q p‖ₑ ^ (2 : ℕ) := ENNReal.rpow_natCast _ _
      _ = ENNReal.ofReal (‖Q p‖ ^ 2) := by
        rw [pow_two, pow_two, ENNReal.ofReal_mul (norm_nonneg _), hn]
  have h₂₀ : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h₂_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hQcont : ContinuousOn Q K :=
    (A.contDiffOn_hmChartJet u hsmooth i j 0 I).continuousOn.mono hKi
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
