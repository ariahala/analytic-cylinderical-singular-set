import Schauder.Geometry.Link.Sobolev.LinkThirdSobolevRestrictionInjective
import Schauder.Geometry.Link.Sobolev.LinkFullChartCoordinateJetCLM
import Schauder.Geometry.Link.Sobolev.LinkCompactCoordinateJetDerivativeCLM
import Schauder.Geometry.Link.Sobolev.LinkSphericalSmoothJetsSpan

namespace Schauder

open Filter MeasureTheory TopologicalSpace
open scoped BigOperators ContDiff ENNReal Topology

open private third_lp_norm_mono third_sum_normLp_ae third_sum_normLp_tendsto_zero
  third_normLp third_openRestriction third_ae_on_open third_projection_contract
  third_sum_bound third_weight_bound third_compact_cover
  from Schauder.Geometry.Link.Sobolev.LinkThirdSobolevRestrictionInjective

noncomputable section

private abbrev SuccRep {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (s : ℕ) (z : LinkSobolev A s) (u : SmoothNormalSection A) :=
  ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
    (z.val t) p = weightedJetComponent A u t p

set_option maxHeartbeats 1200000 in
private theorem succ_coordinate_limits {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkSobolev A (s + 1)) (hv : lowerLinkSobolevCLM A (Nat.le_succ s) v = 0)
    (z : ℕ → LinkSobolev A (s + 1)) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → SmoothNormalSection A) (hu : ∀ n, SuccRep A (s + 1) (z n) (u n))
    (i : Fin A.count) (I : Fin s → Fin l) (U : Opens (Vec l)) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) (hUK : (U : Set (Vec l)) ⊆ K) :
    let μ := (volume : Measure (Vec l)).restrict U
    let f (n : ℕ) (p : Vec l) := linkChartJet (A.param i) (u n).val s p I
    ∃ Q : ℕ → Lp (Vec d) 2 μ, ∃ D : ℕ → Lp (Vec l →L[ℝ] Vec d) 2 μ,
      Tendsto Q atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 0) ∧
      (∀ n, (Q n : Vec l → Vec d) =ᵐ[μ] f n) ∧
      (∀ n, (D n : Vec l → (Vec l →L[ℝ] Vec d)) =ᵐ[μ] fderiv ℝ (f n)) := by
  let μ := (volume : Measure (Vec l)).restrict U
  let f (n : ℕ) (p : Vec l) := linkChartJet (A.param i) (u n).val s p I
  let R := lowerLinkSobolevCLM A (Nat.le_succ s)
  have hR : Tendsto (fun n => R (z n)) atTop (𝓝 0) := by
    have h := (R.continuous.tendsto v).comp hz
    rwa [show R v = 0 from hv] at h
  have huLower (n : ℕ) : SuccRep A s (R (z n)) (u n) := by
    intro t
    let t' : LinkJetIndex A (s + 1) := ⟨⟨t.1.val, by have ht := t.1.isLt; omega⟩, t.2⟩
    change ∀ᵐ p ∂(volume : Measure (Vec l)),
      ((z n).val t') p = weightedJetComponent A (u n) t' p
    exact hu n t'
  obtain ⟨T, hT⟩ := A.exists_fullChartCoordinateJetCLM hsphere
    (show s ≤ s from le_rfl) i I K hK hKi
  obtain ⟨S, hS⟩ := A.exists_compactCoordinateJetDerivativeCLM hsphere
    (show s + 1 ≤ s + 1 from le_rfl) i I K hK hKi
  obtain ⟨RQ, hRQ⟩ := third_openRestriction (E := Vec d) U K hUK
  obtain ⟨RD, hRD⟩ := third_openRestriction (E := Vec l →L[ℝ] Vec d) U K hUK
  let Q (n : ℕ) := RQ (T (R (z n)))
  let D (n : ℕ) := RD (S (z n))
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have hTlim : Tendsto (fun n => T (R (z n))) atTop
        (𝓝 (T (0 : LinkSobolev A s))) :=
      (T.continuous.tendsto (0 : LinkSobolev A s)).comp hR
    have h : Tendsto Q atTop (𝓝 (RQ (T (0 : LinkSobolev A s)))) :=
      (RQ.continuous.tendsto (T (0 : LinkSobolev A s))).comp hTlim
    simpa only [map_zero] using h
  have hQae (n : ℕ) : (Q n : Vec l → Vec d) =ᵐ[μ] f n :=
    (hRQ _).trans (third_ae_on_open hUK (hT (R (z n)) (u n) (huLower n)))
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
    (A.contDiffOn_linkChartJet hsphere (u n) i s I 1).mono (hUK.trans hKi)
  have hG := eq_zero_of_local_L2_fderiv_limit U f hf hm hd G
    (hmeq.symm ▸ hQ) (hdeq.symm ▸ hD)
  exact ⟨Q, D, hQ, hG ▸ hD, hQae, hDae⟩

set_option maxHeartbeats 1600000 in
private theorem succ_chart_bound {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) p, p ∈ K →
      ∀ J : Fin (s + 1) → Fin l,
        ‖linkChartJet (A.param i) u.val (s + 1) p J‖ ≤
          (∑ I : Fin s → Fin l,
            ‖fderiv ℝ (fun q => linkChartJet (A.param i) u.val s q I) p‖) +
          C * (∑ I : Fin s → Fin l, ‖linkChartJet (A.param i) u.val s p I‖) := by
  classical
  let x := A.param i
  have hcoeff (e : Fin l × Fin l × Fin l) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ K,
        ‖linkChristoffel x p e.1 e.2.1 e.2.2‖ ≤ b := by
    let g (p : Vec l) := ‖linkChristoffel x p e.1 e.2.1 e.2.2‖
    have hg : ContinuousOn g K :=
      ((A.contDiffOn_linkChristoffel i e.1 e.2.1 e.2.2 0).continuousOn.norm).mono hKi
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    exact ⟨max b 0, le_max_right _ _, fun p hp =>
      (hb (show g p ∈ g '' K from ⟨p, hp, rfl⟩)).trans (le_max_left _ _)⟩
  choose b hb hbc using hcoeff
  let B : ℝ := ∑ e, b e
  have hB : 0 ≤ B := Finset.sum_nonneg fun e _ => hb e
  have hΓ (p : Vec l) (hp : p ∈ K) (r a t : Fin l) :
      ‖linkChristoffel x p r a t‖ ≤ B :=
    (hbc (r, a, t) p hp).trans
      (Finset.single_le_sum (fun e _ => hb e) (Finset.mem_univ (r, a, t)))
  refine ⟨(s : ℝ) * (l : ℝ) * B, by positivity, ?_⟩
  intro u p hp J
  let Q (I : Fin s → Fin l) (q : Vec l) := linkChartJet x u.val s q I
  let V : ℝ := ∑ I, ‖Q I p‖
  let W : ℝ := ∑ I, ‖fderiv ℝ (Q I) p‖
  have hV (I : Fin s → Fin l) : ‖Q I p‖ ≤ V :=
    Finset.single_le_sum (fun j _ => norm_nonneg (Q j p)) (Finset.mem_univ I)
  have hW (I : Fin s → Fin l) : ‖fderiv ℝ (Q I) p‖ ≤ W :=
    Finset.single_le_sum (fun j _ => norm_nonneg (fderiv ℝ (Q j) p)) (Finset.mem_univ I)
  have hpartial (r : Fin l) (I : Fin s → Fin l) : ‖chartPartial r (Q I) p‖ ≤ W := by
    let e := EuclideanSpace.single r (1 : ℝ)
    have he : ‖e‖ = 1 := by
      simpa only [e, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one r
    change ‖fderiv ℝ (Q I) p e‖ ≤ W
    exact ((fderiv ℝ (Q I) p).le_opNorm e).trans (by rw [he, mul_one]; exact hW I)
  have hterm (r a t : Fin l) (I : Fin s → Fin l) :
      ‖linkChristoffel x p r a t • Q I p‖ ≤ B * V := by
    rw [norm_smul]
    exact mul_le_mul (hΓ p hp r a t) (hV I) (norm_nonneg _) hB
  change ‖linkChartJet x u.val (s + 1) p J‖ ≤ W + ((s : ℝ) * (l : ℝ) * B) * V
  rw [linkChartJet]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (third_projection_contract (fun q => x q) p _).trans (hpartial _ _)
  · first
    | calc
        _ ≤ (Fintype.card (Fin s) : ℝ) * ((Fintype.card (Fin l) : ℝ) * (B * V)) :=
          third_sum_bound _ _ fun _ => third_sum_bound _ _ fun _ => hterm _ _ _ _
        _ = _ := by simp only [Fintype.card_fin]; ring
    | calc
        _ ≤ (Fintype.card (Fin s × Fin l) : ℝ) * (B * V) :=
          third_sum_bound _ _ fun _ => hterm _ _ _ _
        _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring

set_option maxHeartbeats 2400000 in
private theorem succ_component_zero_on_open {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkSobolev A (s + 1)) (hv : lowerLinkSobolevCLM A (Nat.le_succ s) v = 0)
    (z : ℕ → LinkSobolev A (s + 1)) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → SmoothNormalSection A) (hu : ∀ n, SuccRep A (s + 1) (z n) (u n))
    (i : Fin A.count) (a : Fin (s + 1) → Fin d) (U : Opens (Vec l)) (K : Set (Vec l))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) (hUK : (U : Set (Vec l)) ⊆ K) :
    ∀ᵐ p ∂((volume : Measure (Vec l)).restrict U),
      (v.val ⟨⟨s + 1, Nat.lt_succ_self _⟩, i, a⟩) p = 0 := by
  classical
  let μ := (volume : Measure (Vec l)).restrict U
  let x := A.param i
  choose Q D hQ hD hQae hDae using fun I : Fin s → Fin l =>
    succ_coordinate_limits A hsphere v hv z hz u hu i I U K hK hKi hUK
  let V (n : ℕ) : Lp ℝ 2 μ := ∑ I, third_normLp (Q I n)
  let W (n : ℕ) : Lp ℝ 2 μ := ∑ I, third_normLp (D I n)
  have hV : Tendsto V atTop (𝓝 0) := third_sum_normLp_tendsto_zero Finset.univ Q hQ
  have hW : Tendsto W atTop (𝓝 0) := third_sum_normLp_tendsto_zero Finset.univ D hD
  have hVae (n : ℕ) : ∀ᵐ p ∂μ,
      V n p = ∑ I : Fin s → Fin l, ‖linkChartJet x (u n).val s p I‖ := by
    filter_upwards [third_sum_normLp_ae Finset.univ (fun I => Q I n),
      ae_all_iff.mpr (fun I => hQae I n)] with p hp hIp
    exact hp.trans (Finset.sum_congr rfl fun I _ => congrArg norm (hIp I))
  have hWae (n : ℕ) : ∀ᵐ p ∂μ,
      W n p = ∑ I : Fin s → Fin l,
        ‖fderiv ℝ (fun q => linkChartJet x (u n).val s q I) p‖ := by
    filter_upwards [third_sum_normLp_ae Finset.univ (fun I => D I n),
      ae_all_iff.mpr (fun I => hDae I n)] with p hp hIp
    exact hp.trans (Finset.sum_congr rfl fun I _ => congrArg norm (hIp I))
  obtain ⟨C, hC, hchart⟩ := succ_chart_bound (s := s) A i K hK hKi
  obtain ⟨B, hB, hframe⟩ :=
    A.exists_norm_linkFrameJet_le_sum_chartJet_on_compact i K hK hKi (s + 1)
  obtain ⟨b, hb, hweight⟩ := third_weight_bound A i K hK hKi
  let weight (p : Vec l) : ℝ := Real.sqrt (Real.sqrt (linkChartMetric x p).det)
  let N : ℝ := Fintype.card (Fin (s + 1) → Fin l)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let M := b * (B * N)
  have hM : 0 ≤ M := mul_nonneg hb (mul_nonneg hB hN)
  let G (n : ℕ) : Lp ℝ 2 μ := W n + C • V n
  let F (n : ℕ) : Lp ℝ 2 μ := M • G n
  have hCconst : Tendsto (fun _ : ℕ => C) atTop (𝓝 C) := tendsto_const_nhds
  have hG : Tendsto G atTop (𝓝 0) := by
    simpa only [smul_zero, add_zero] using hW.add (hCconst.smul hV)
  have hMconst : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
  have hF : Tendsto F atTop (𝓝 0) := by
    simpa only [smul_zero] using hMconst.smul hG
  let t : LinkJetIndex A (s + 1) := ⟨⟨s + 1, Nat.lt_succ_self _⟩, i, a⟩
  let R := LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 U
  let L : LinkJetL2 A (s + 1) →L[ℝ] Lp (Vec d) 2 μ :=
    R.comp (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun _ : LinkJetIndex A (s + 1) => Lp (Vec d) 2 volume) t)
  have hbound (n : ℕ) : ∀ᵐ p ∂μ, ‖L (z n).val p‖ ≤ ‖F n p‖ := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) ((z n).val t),
      ae_restrict_of_ae (hu n t), ae_restrict_mem (μ := (volume : Measure (Vec l)))
        U.isOpen.measurableSet, hVae n, hWae n, Lp.coeFn_add (W n) (C • V n),
      Lp.coeFn_smul C (V n), Lp.coeFn_smul M (G n)]
      with p hR hjet hp hVp hWp hadd hsmul hscale
    change (G n) p = W n p + (C • V n) p at hadd
    change (C • V n) p = C * V n p at hsmul
    change F n p = M * G n p at hscale
    have hpK := hUK hp
    let r := (∑ I : Fin s → Fin l,
      ‖fderiv ℝ (fun q => linkChartJet x (u n).val s q I) p‖) +
      C * (∑ I : Fin s → Fin l, ‖linkChartJet x (u n).val s p I‖)
    have hr : 0 ≤ r := add_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hFp : F n p = M * r := by rw [hscale, hadd, hsmul, hVp, hWp]
    change ‖R ((z n).val t) p‖ ≤ ‖F n p‖
    rw [hR, hjet, hFp, Real.norm_of_nonneg (mul_nonneg hM hr)]
    change ‖(A.integrationCell i).indicator
      (fun q => weight q • linkFrameJet x (u n).val (s + 1) a q) p‖ ≤ M * r
    by_cases hcell : p ∈ A.integrationCell i
    · have hsum : (∑ J : Fin (s + 1) → Fin l,
          ‖linkChartJet x (u n).val (s + 1) p J‖) ≤ N * r := by
        calc
          _ ≤ ∑ _ : Fin (s + 1) → Fin l, r :=
            Finset.sum_le_sum fun J _ => hchart (u n) p hpK J
          _ = _ := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hframep : ‖linkFrameJet x (u n).val (s + 1) a p‖ ≤ (B * N) * r :=
        ((hframe (u n) p hpK a).trans (mul_le_mul_of_nonneg_left hsum hB)).trans_eq
          (mul_assoc B N r).symm
      rw [Set.indicator_of_mem hcell, norm_smul, Real.norm_eq_abs]
      calc
        |weight p| * ‖linkFrameJet x (u n).val (s + 1) a p‖ ≤ b * ((B * N) * r) :=
          mul_le_mul (hweight p hpK) hframep (norm_nonneg _) hb
        _ = M * r := (mul_assoc b (B * N) r).symm
    · rw [Set.indicator_of_notMem hcell, norm_zero]
      exact mul_nonneg hM hr
  have hzero : Tendsto (fun n => L (z n).val) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => third_lp_norm_mono _ _ (hbound n)) (tendsto_zero_iff_norm_tendsto_zero.mp hF)
  have hcont : Continuous (fun w : LinkSobolev A (s + 1) => L w.val) :=
    L.continuous.comp continuous_subtype_val
  have hL : L v.val = 0 := tendsto_nhds_unique ((hcont.tendsto v).comp hz) hzero
  have hRv : R (v.val t) = 0 := hL
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec l)) (v.val t),
    Lp.coeFn_zero (Vec d) (2 : ℝ≥0∞) μ] with p hp hzero
  change R (v.val t) p = (v.val t) p at hp
  rw [hRv] at hp
  exact hp.symm.trans hzero

set_option maxHeartbeats 1200000 in
private theorem succ_component_zero {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkSobolev A (s + 1)) (hv : lowerLinkSobolevCLM A (Nat.le_succ s) v = 0)
    (z : ℕ → LinkSobolev A (s + 1)) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → SmoothNormalSection A) (hu : ∀ n, SuccRep A (s + 1) (z n) (u n))
    (i : Fin A.count) (a : Fin (s + 1) → Fin d) :
    v.val ⟨⟨s + 1, Nat.lt_succ_self _⟩, i, a⟩ = 0 := by
  classical
  let t : LinkJetIndex A (s + 1) := ⟨⟨s + 1, Nat.lt_succ_self _⟩, i, a⟩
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
    obtain ⟨F, hF⟩ := (hK n).elim_finite_subcover O (fun _ => Metric.isOpen_ball) hcov
    have hball_ae (c : ↥F) : ∀ᵐ p ∂(volume : Measure (Vec l)),
        p ∈ O c.val → (v.val t) p = 0 := by
      let U : Opens (Vec l) := ⟨O c.val, Metric.isOpen_ball⟩
      let H := Metric.closedBall (c.val : Vec l) (ε c.val)
      exact (ae_restrict_iff' U.isOpen.measurableSet).mp
        (succ_component_zero_on_open A hsphere v hv z hz u hu i a U H
          (isCompact_closedBall _ _) (hsub c.val) Metric.ball_subset_closedBall)
    filter_upwards [ae_all_iff.mpr hball_ae] with p hp hpK
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hF hpK)
    obtain ⟨hcF, hpc⟩ := Set.mem_iUnion.mp hc
    exact hp ⟨c, hcF⟩ hpc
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

/-- Forgetting the top covariant jet order is injective on the spherical smooth-jet completion. -/
theorem lowerLinkSobolevCLM_succ_injective {l d s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    Function.Injective (lowerLinkSobolevCLM A (Nat.le_succ s)) := by
  classical
  let R := lowerLinkSobolevCLM A (Nat.le_succ s)
  apply R.toLinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hvR : R v = 0 := LinearMap.mem_ker.mp hv
  have hvcl : v.val ∈ closure (smoothLinkJets A (s + 1)) := by
    have h : v.val ∈ closure
        ((Submodule.span ℝ (smoothLinkJets A (s + 1)) :
          Submodule ℝ (LinkJetL2 A (s + 1))) : Set (LinkJetL2 A (s + 1))) := v.property
    rwa [span_smoothLinkJets_eq A hsphere (s + 1)] at h
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.mp hvcl
  let z (n : ℕ) : LinkSobolev A (s + 1) :=
    ⟨y n, subset_closure (Submodule.subset_span (hy n))⟩
  let u (n : ℕ) : SmoothNormalSection A := Classical.choose (hy n)
  have hu (n : ℕ) : SuccRep A (s + 1) (z n) (u n) := Classical.choose_spec (hy n)
  have hz : Tendsto z atTop (𝓝 v) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hylim ε hε
    exact ⟨N, fun n hn => hN n hn⟩
  have hvval : v.val = 0 := by
    ext t : 1
    rcases t with ⟨⟨j, hj⟩, i, a⟩
    rw [PiLp.zero_apply]
    by_cases htop : j = s + 1
    · subst j
      exact succ_component_zero A hsphere v hvR z hz u hu i a
    · let tLower : LinkJetIndex A s := ⟨⟨j, by omega⟩, i, a⟩
      have h := congrArg (fun w : LinkSobolev A s => w.val tLower) hvR
      change v.val ⟨⟨j, hj⟩, i, a⟩ = (0 : LinkJetL2 A s) tLower at h
      simpa only [PiLp.zero_apply] using h
  have hvzero : v = 0 := Subtype.ext hvval
  rw [hvzero]
  exact (⊥ : Submodule ℝ (LinkSobolev A (s + 1))).zero_mem

end

end Schauder
