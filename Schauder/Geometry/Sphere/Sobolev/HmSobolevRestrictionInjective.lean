import Schauder.Geometry.Sphere.Sobolev.HmCompactTangentJetCLM
import Schauder.Geometry.Sphere.Sobolev.HmTangentJetCellSupport
import Schauder.Geometry.Sphere.Sobolev.HmSobolevRestriction
import Schauder.Geometry.Link.Sobolev.LinkThirdSobolevRestrictionInjective
import Schauder.Geometry.Link.Jets.LinkCompactFrameJetCoordinateBound

/-! Closed weak coordinate differentiation makes the completed tangent
jet of every order determined by its value. -/

namespace Schauder

open Filter MeasureTheory TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

open private third_lp_norm_mono third_sum_normLp_ae third_sum_normLp_tendsto_zero
  third_normLp third_openRestriction third_ae_on_open third_sum_bound third_weight_bound third_compact_cover
  from Schauder.Geometry.Link.Sobolev.LinkThirdSobolevRestrictionInjective
open private continuousAt_projectedChartCoeff_secondFrame
  from Schauder.Geometry.Link.Jets.LinkCompactSecondFrameJetUpperBound
open private inner_hmTangentProjection_radial
  from Schauder.Geometry.Sphere.Sobolev.HmAllOrderTangentFrameJets

noncomputable section

private theorem norm_hmTangentProjection_le (θ : hmSphere) (w : Vec 3) :
    ‖hmTangentProjection θ w‖ ≤ ‖w‖ := by
  let z : Vec 3 := ⟪w, θ.val⟫_ℝ • θ.val
  have hdecomp : hmTangentProjection θ w + z = w := sub_add_cancel _ _
  have hortho : ⟪hmTangentProjection θ w, z⟫_ℝ = 0 := by
    rw [show z = ⟪w, θ.val⟫_ℝ • θ.val from rfl, real_inner_smul_right,
      inner_hmTangentProjection_radial, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hortho
  rw [hdecomp] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pow_two, pow_two, h]
  exact le_add_of_nonneg_right (mul_self_nonneg ‖z‖)

private theorem exists_norm_hmTangentFrameJet_le_sum_chartJet_on_compact
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (K : Set (Vec 2)) (hK : IsCompact K)
    (hKsource : K ⊆ (A.param i).source) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : hmSphere → Vec 3) (p : Vec 2), p ∈ K →
        ∀ a : Fin j → Fin 3,
          ‖hmTangentFrameJet (A.param i) u j a p‖ ≤
            C * ∑ I : Fin j → Fin 2, ‖hmChartJet (A.param i) u j p I‖ := by
  classical
  let x := A.param i
  have hentry (e : Fin 2 × Fin 3) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ p ∈ K, ‖projectedChartCoeff x p e.1 e.2‖ ≤ c := by
    let g (p : Vec 2) : ℝ := ‖projectedChartCoeff x p e.1 e.2‖
    have hg : ContinuousOn g K := fun p hp =>
      (continuousAt_projectedChartCoeff_secondFrame A i
        (hKsource hp) e.1 e.2).norm.continuousWithinAt
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro p hp
    exact (hb (show g p ∈ g '' K from ⟨p, hp, rfl⟩)).trans (le_max_left _ _)
  choose c hc hcb using hentry
  have hbound : ∃ B : ℝ, 1 ≤ B ∧
      ∀ p ∈ K, ∀ (b : Fin 2) (a : Fin 3), ‖projectedChartCoeff x p b a‖ ≤ B := by
    by_cases h : Nonempty (Fin 2 × Fin 3)
    · let S : ℝ := ∑ e : Fin 2 × Fin 3, c e
      have hS : 0 ≤ S := Finset.sum_nonneg fun e _ => hc e
      refine ⟨1 + S, le_add_of_nonneg_right hS, ?_⟩
      intro p hp b a
      calc
        _ ≤ c (b, a) := hcb (b, a) p hp
        _ ≤ S := Finset.single_le_sum (fun e _ => hc e) (Finset.mem_univ (b, a))
        _ ≤ 1 + S := le_add_of_nonneg_left zero_le_one
    · refine ⟨1, le_rfl, ?_⟩
      intro p hp b a
      exact (h ⟨(b, a)⟩).elim
  obtain ⟨B, hB, hcoeff⟩ := hbound
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B ^ j, pow_nonneg hB0 _, ?_⟩
  intro u p hp a
  have hprod (I : Fin j → Fin 2) :
      (∏ b : Fin j, ‖projectedChartCoeff x p (I b) (a b)‖) ≤ B ^ j := by
    have h (s : Finset (Fin j)) :
        (∏ b ∈ s, ‖projectedChartCoeff x p (I b) (a b)‖) ≤ ∏ _ ∈ s, B := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, le_rfl]
      | insert b s hb ih =>
        simp only [Finset.prod_insert hb]
        exact mul_le_mul (hcoeff p hp (I b) (a b)) ih
          (Finset.prod_nonneg fun c _ => norm_nonneg (projectedChartCoeff x p (I c) (a c))) hB0
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h Finset.univ
  change ‖∑ I : Fin j → Fin 2,
      (∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) •
        hmChartJet x u j p I‖ ≤
    B ^ j * ∑ I : Fin j → Fin 2, ‖hmChartJet x u j p I‖
  calc
    _ ≤ ∑ I : Fin j → Fin 2,
        ‖(∏ b : Fin j, projectedChartCoeff x p (I b) (a b)) •
          hmChartJet x u j p I‖ := norm_sum_le _ _
    _ ≤ ∑ I : Fin j → Fin 2, B ^ j * ‖hmChartJet x u j p I‖ := by
      refine Finset.sum_le_sum fun I _ => ?_
      rw [norm_smul, norm_prod]
      exact mul_le_mul_of_nonneg_right (hprod I) (norm_nonneg _)
    _ = _ := by rw [Finset.mul_sum]


private abbrev HmSuccRep
    (A : LinkAtlas 2 hmSphere) (s : ℕ) (z : ↥(hmTangentSobolevSubspace A s)) (u : hmSphere → Vec 3) :=
  ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
    (z.val t) p = hmWeightedJet A u t p

set_option maxHeartbeats 1200000 in
private theorem succ_coordinate_limits {s : ℕ} (A : LinkAtlas 2 hmSphere)
    (v : ↥(hmTangentSobolevSubspace A (s + 1))) (hv : lowerHmTangentSobolevCLM A (Nat.le_succ s) v = 0)
    (z : ℕ → ↥(hmTangentSobolevSubspace A (s + 1))) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → hmSphere → Vec 3) (hut : ∀ n θ, ⟪u n θ, θ.val⟫_ℝ = 0)
    (hus : ∀ n (i : Fin A.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u n ((A.param i) p)) (A.param i).source)
    (hu : ∀ n, HmSuccRep A (s + 1) (z n) (u n))
    (i : Fin A.count) (I : Fin s → Fin 2) (U : Opens (Vec 2)) (K : Set (Vec 2))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) (hUK : (U : Set (Vec 2)) ⊆ K) :
    let μ := (volume : Measure (Vec 2)).restrict U
    let f (n : ℕ) (p : Vec 2) := hmChartJet (A.param i) (u n) s p I
    ∃ Q : ℕ → Lp (Vec 3) 2 μ, ∃ D : ℕ → Lp (Vec 2 →L[ℝ] Vec 3) 2 μ,
      Tendsto Q atTop (𝓝 0) ∧ Tendsto D atTop (𝓝 0) ∧
      (∀ n, (Q n : Vec 2 → Vec 3) =ᵐ[μ] f n) ∧
      (∀ n, (D n : Vec 2 → (Vec 2 →L[ℝ] Vec 3)) =ᵐ[μ] fderiv ℝ (f n)) := by
  let μ := (volume : Measure (Vec 2)).restrict U
  let f (n : ℕ) (p : Vec 2) := hmChartJet (A.param i) (u n) s p I
  let R := lowerHmTangentSobolevCLM A (Nat.le_succ s)
  have hR : Tendsto (fun n => R (z n)) atTop (𝓝 0) := by
    have h := (R.continuous.tendsto v).comp hz
    rwa [show R v = 0 from hv] at h
  have huLower (n : ℕ) : HmSuccRep A s (R (z n)) (u n) := by
    intro t
    let t' : LinkJetIndex A (s + 1) := ⟨⟨t.1.val, by have ht := t.1.isLt; omega⟩, t.2⟩
    change ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ((z n).val t') p = hmWeightedJet A (u n) t' p
    exact hu n t'
  obtain ⟨T, hT⟩ := A.exists_hmCompactChartJetCLM
    (show s ≤ s from le_rfl) i I K hK hKi
  obtain ⟨S, hS⟩ := A.exists_hmCompactChartJetDerivativeCLM i s I K hK hKi
  obtain ⟨RQ, hRQ⟩ := third_openRestriction (E := Vec 3) U K hUK
  obtain ⟨RD, hRD⟩ := third_openRestriction (E := Vec 2 →L[ℝ] Vec 3) U K hUK
  let Q (n : ℕ) := RQ (T (R (z n)))
  let D (n : ℕ) := RD (S (z n))
  have hQ : Tendsto Q atTop (𝓝 0) := by
    have hTlim : Tendsto (fun n => T (R (z n))) atTop
        (𝓝 (T (0 : ↥(hmTangentSobolevSubspace A s)))) :=
      (T.continuous.tendsto (0 : ↥(hmTangentSobolevSubspace A s))).comp hR
    have h : Tendsto Q atTop (𝓝 (RQ (T (0 : ↥(hmTangentSobolevSubspace A s))))) :=
      (RQ.continuous.tendsto (T (0 : ↥(hmTangentSobolevSubspace A s)))).comp hTlim
    simpa only [map_zero] using h
  have hQae (n : ℕ) : (Q n : Vec 2 → Vec 3) =ᵐ[μ] f n :=
    (hRQ _).trans (third_ae_on_open hUK (hT (R (z n)) (u n) (hut n) (hus n) (huLower n)))
  have hDae (n : ℕ) : (D n : Vec 2 → (Vec 2 →L[ℝ] Vec 3)) =ᵐ[μ] fderiv ℝ (f n) :=
    (hRD _).trans (third_ae_on_open hUK (hS (z n) (u n) (hut n) (hus n) (hu n)))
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
    (A.contDiffOn_hmChartJet (u n) (hus n) i s 1 I).mono (hUK.trans hKi)
  have hG := eq_zero_of_local_L2_fderiv_limit U f hf hm hd G
    (hmeq.symm ▸ hQ) (hdeq.symm ▸ hD)
  exact ⟨Q, D, hQ, hG ▸ hD, hQae, hDae⟩

set_option maxHeartbeats 1600000 in
private theorem succ_chart_bound {s : ℕ} (A : LinkAtlas 2 hmSphere) (i : Fin A.count) (K : Set (Vec 2))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : hmSphere → Vec 3) p, p ∈ K →
      ∀ J : Fin (s + 1) → Fin 2,
        ‖hmChartJet (A.param i) u (s + 1) p J‖ ≤
          (∑ I : Fin s → Fin 2,
            ‖fderiv ℝ (fun q => hmChartJet (A.param i) u s q I) p‖) +
          C * (∑ I : Fin s → Fin 2, ‖hmChartJet (A.param i) u s p I‖) := by
  classical
  let x := A.param i
  have hcoeff (e : Fin 2 × Fin 2 × Fin 2) :
      ∃ b : ℝ, 0 ≤ b ∧ ∀ p ∈ K,
        ‖linkChristoffel x p e.1 e.2.1 e.2.2‖ ≤ b := by
    let g (p : Vec 2) := ‖linkChristoffel x p e.1 e.2.1 e.2.2‖
    have hg : ContinuousOn g K :=
      ((A.contDiffOn_linkChristoffel i e.1 e.2.1 e.2.2 0).continuousOn.norm).mono hKi
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    exact ⟨max b 0, le_max_right _ _, fun p hp =>
      (hb (show g p ∈ g '' K from ⟨p, hp, rfl⟩)).trans (le_max_left _ _)⟩
  choose b hb hbc using hcoeff
  let B : ℝ := ∑ e, b e
  have hB : 0 ≤ B := Finset.sum_nonneg fun e _ => hb e
  have hhmSphere (p : Vec 2) (hp : p ∈ K) (r a t : Fin 2) :
      ‖linkChristoffel x p r a t‖ ≤ B :=
    (hbc (r, a, t) p hp).trans
      (Finset.single_le_sum (fun e _ => hb e) (Finset.mem_univ (r, a, t)))
  refine ⟨(s : ℝ) * (2 : ℝ) * B, by positivity, ?_⟩
  intro u p hp J
  let Q (I : Fin s → Fin 2) (q : Vec 2) := hmChartJet x u s q I
  let V : ℝ := ∑ I, ‖Q I p‖
  let W : ℝ := ∑ I, ‖fderiv ℝ (Q I) p‖
  have hV (I : Fin s → Fin 2) : ‖Q I p‖ ≤ V :=
    Finset.single_le_sum (fun j _ => norm_nonneg (Q j p)) (Finset.mem_univ I)
  have hW (I : Fin s → Fin 2) : ‖fderiv ℝ (Q I) p‖ ≤ W :=
    Finset.single_le_sum (fun j _ => norm_nonneg (fderiv ℝ (Q j) p)) (Finset.mem_univ I)
  have hpartial (r : Fin 2) (I : Fin s → Fin 2) : ‖chartPartial r (Q I) p‖ ≤ W := by
    let e := EuclideanSpace.single r (1 : ℝ)
    have he : ‖e‖ = 1 := by
      simpa only [e, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.norm_eq_one r
    change ‖fderiv ℝ (Q I) p e‖ ≤ W
    exact ((fderiv ℝ (Q I) p).le_opNorm e).trans (by rw [he, mul_one]; exact hW I)
  have hterm (r a t : Fin 2) (I : Fin s → Fin 2) :
      ‖linkChristoffel x p r a t • Q I p‖ ≤ B * V := by
    rw [norm_smul]
    exact mul_le_mul (hhmSphere p hp r a t) (hV I) (norm_nonneg _) hB
  change ‖hmChartJet x u (s + 1) p J‖ ≤ W + ((s : ℝ) * (2 : ℝ) * B) * V
  rw [hmChartJet]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_hmTangentProjection_le (x p) _).trans (hpartial _ _)
  · first
    | calc
        _ ≤ (Fintype.card (Fin s) : ℝ) * ((Fintype.card (Fin 2) : ℝ) * (B * V)) :=
          third_sum_bound _ _ fun _ => third_sum_bound _ _ fun _ => hterm _ _ _ _
        _ = _ := by simp only [Fintype.card_fin, Nat.cast_ofNat]; ring
    | calc
        _ ≤ (Fintype.card (Fin s × Fin 2) : ℝ) * (B * V) :=
          third_sum_bound _ _ fun _ => hterm _ _ _ _
        _ = _ := by simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]; ring

set_option maxHeartbeats 2400000 in
private theorem succ_component_zero_on_open {s : ℕ} (A : LinkAtlas 2 hmSphere)
    (v : ↥(hmTangentSobolevSubspace A (s + 1))) (hv : lowerHmTangentSobolevCLM A (Nat.le_succ s) v = 0)
    (z : ℕ → ↥(hmTangentSobolevSubspace A (s + 1))) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → hmSphere → Vec 3) (hut : ∀ n θ, ⟪u n θ, θ.val⟫_ℝ = 0)
    (hus : ∀ n (i : Fin A.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u n ((A.param i) p)) (A.param i).source)
    (hu : ∀ n, HmSuccRep A (s + 1) (z n) (u n))
    (i : Fin A.count) (a : Fin (s + 1) → Fin 3) (U : Opens (Vec 2)) (K : Set (Vec 2))
    (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) (hUK : (U : Set (Vec 2)) ⊆ K) :
    ∀ᵐ p ∂((volume : Measure (Vec 2)).restrict U),
      (v.val ⟨⟨s + 1, Nat.lt_succ_self _⟩, i, a⟩) p = 0 := by
  classical
  let μ := (volume : Measure (Vec 2)).restrict U
  let x := A.param i
  choose Q D hQ hD hQae hDae using fun I : Fin s → Fin 2 =>
    succ_coordinate_limits A v hv z hz u hut hus hu i I U K hK hKi hUK
  let V (n : ℕ) : Lp ℝ 2 μ := ∑ I, third_normLp (Q I n)
  let W (n : ℕ) : Lp ℝ 2 μ := ∑ I, third_normLp (D I n)
  have hV : Tendsto V atTop (𝓝 0) := third_sum_normLp_tendsto_zero Finset.univ Q hQ
  have hW : Tendsto W atTop (𝓝 0) := third_sum_normLp_tendsto_zero Finset.univ D hD
  have hVae (n : ℕ) : ∀ᵐ p ∂μ,
      V n p = ∑ I : Fin s → Fin 2, ‖hmChartJet x (u n) s p I‖ := by
    filter_upwards [third_sum_normLp_ae Finset.univ (fun I => Q I n),
      ae_all_iff.mpr (fun I => hQae I n)] with p hp hIp
    exact hp.trans (Finset.sum_congr rfl fun I _ => congrArg norm (hIp I))
  have hWae (n : ℕ) : ∀ᵐ p ∂μ,
      W n p = ∑ I : Fin s → Fin 2,
        ‖fderiv ℝ (fun q => hmChartJet x (u n) s q I) p‖ := by
    filter_upwards [third_sum_normLp_ae Finset.univ (fun I => D I n),
      ae_all_iff.mpr (fun I => hDae I n)] with p hp hIp
    exact hp.trans (Finset.sum_congr rfl fun I _ => congrArg norm (hIp I))
  obtain ⟨C, hC, hchart⟩ := succ_chart_bound (s := s) A i K hK hKi
  obtain ⟨B, hB, hframe⟩ :=
    exists_norm_hmTangentFrameJet_le_sum_chartJet_on_compact A i K hK hKi (s + 1)
  obtain ⟨b, hb, hweight⟩ := third_weight_bound A i K hK hKi
  let weight (p : Vec 2) : ℝ := Real.sqrt (Real.sqrt (linkChartMetric x p).det)
  let N : ℝ := Fintype.card (Fin (s + 1) → Fin 2)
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
  let R := LpToLpRestrictCLM (Vec 2) (Vec 3) ℝ volume 2 U
  let L : LinkJetL2 A (s + 1) →L[ℝ] Lp (Vec 3) 2 μ :=
    R.comp (PiLp.proj (p := 2) (𝕜 := ℝ)
      (β := fun _ : LinkJetIndex A (s + 1) => Lp (Vec 3) 2 volume) t)
  have hbound (n : ℕ) : ∀ᵐ p ∂μ, ‖L (z n).val p‖ ≤ ‖F n p‖ := by
    filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec 2)) ((z n).val t),
      ae_restrict_of_ae (hu n t), ae_restrict_mem (μ := (volume : Measure (Vec 2)))
        U.isOpen.measurableSet, hVae n, hWae n, Lp.coeFn_add (W n) (C • V n),
      Lp.coeFn_smul C (V n), Lp.coeFn_smul M (G n)]
      with p hR hjet hp hVp hWp hadd hsmul hscale
    change (G n) p = W n p + (C • V n) p at hadd
    change (C • V n) p = C * V n p at hsmul
    change F n p = M * G n p at hscale
    have hpK := hUK hp
    let r := (∑ I : Fin s → Fin 2,
      ‖fderiv ℝ (fun q => hmChartJet x (u n) s q I) p‖) +
      C * (∑ I : Fin s → Fin 2, ‖hmChartJet x (u n) s p I‖)
    have hr : 0 ≤ r := add_nonneg
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    have hFp : F n p = M * r := by rw [hscale, hadd, hsmul, hVp, hWp]
    change ‖R ((z n).val t) p‖ ≤ ‖F n p‖
    rw [hR, hjet, hFp, Real.norm_of_nonneg (mul_nonneg hM hr)]
    change ‖(A.integrationCell i).indicator
      (fun q => weight q • hmTangentFrameJet x (u n) (s + 1) a q) p‖ ≤ M * r
    by_cases hcell : p ∈ A.integrationCell i
    · have hsum : (∑ J : Fin (s + 1) → Fin 2,
          ‖hmChartJet x (u n) (s + 1) p J‖) ≤ N * r := by
        calc
          _ ≤ ∑ _ : Fin (s + 1) → Fin 2, r :=
            Finset.sum_le_sum fun J _ => hchart (u n) p hpK J
          _ = _ := by simp only [N, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hframep : ‖hmTangentFrameJet x (u n) (s + 1) a p‖ ≤ (B * N) * r :=
        ((hframe (u n) p hpK a).trans (mul_le_mul_of_nonneg_left hsum hB)).trans_eq
          (mul_assoc B N r).symm
      rw [Set.indicator_of_mem hcell, norm_smul, Real.norm_eq_abs]
      calc
        |weight p| * ‖hmTangentFrameJet x (u n) (s + 1) a p‖ ≤ b * ((B * N) * r) :=
          mul_le_mul (hweight p hpK) hframep (norm_nonneg _) hb
        _ = M * r := (mul_assoc b (B * N) r).symm
    · rw [Set.indicator_of_notMem hcell, norm_zero]
      exact mul_nonneg hM hr
  have hzero : Tendsto (fun n => L (z n).val) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _)
      (fun n => third_lp_norm_mono _ _ (hbound n)) (tendsto_zero_iff_norm_tendsto_zero.mp hF)
  have hcont : Continuous (fun w : ↥(hmTangentSobolevSubspace A (s + 1)) => L w.val) :=
    L.continuous.comp continuous_subtype_val
  have hL : L v.val = 0 := tendsto_nhds_unique ((hcont.tendsto v).comp hz) hzero
  have hRv : R (v.val t) = 0 := hL
  filter_upwards [LpToLpRestrictCLM_coeFn ℝ (U : Set (Vec 2)) (v.val t),
    Lp.coeFn_zero (Vec 3) (2 : ℝ≥0∞) μ] with p hp hzero
  change R (v.val t) p = (v.val t) p at hp
  rw [hRv] at hp
  exact hp.symm.trans hzero

set_option maxHeartbeats 1200000 in
private theorem succ_component_zero {s : ℕ} (A : LinkAtlas 2 hmSphere)
    (v : ↥(hmTangentSobolevSubspace A (s + 1))) (hv : lowerHmTangentSobolevCLM A (Nat.le_succ s) v = 0)
    (z : ℕ → ↥(hmTangentSobolevSubspace A (s + 1))) (hz : Tendsto z atTop (𝓝 v))
    (u : ℕ → hmSphere → Vec 3) (hut : ∀ n θ, ⟪u n θ, θ.val⟫_ℝ = 0)
    (hus : ∀ n (i : Fin A.count) (m : ℕ),
      ContDiffOn ℝ m (fun p => u n ((A.param i) p)) (A.param i).source)
    (hu : ∀ n, HmSuccRep A (s + 1) (z n) (u n))
    (i : Fin A.count) (a : Fin (s + 1) → Fin 3) :
    v.val ⟨⟨s + 1, Nat.lt_succ_self _⟩, i, a⟩ = 0 := by
  classical
  let t : LinkJetIndex A (s + 1) := ⟨⟨s + 1, Nat.lt_succ_self _⟩, i, a⟩
  let S := (A.param i).source
  have hS : IsOpen S := (A.param i).open_source
  obtain ⟨K, hK, hKi, hcover⟩ := third_compact_cover S hS
  have hlocal (n : ℕ) : ∀ᵐ p ∂(volume : Measure (Vec 2)), p ∈ K n → (v.val t) p = 0 := by
    have hball (c : K n) : ∃ ε : ℝ, 0 < ε ∧ Metric.closedBall (c : Vec 2) ε ⊆ S := by
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp hS c (hKi n c.property)
      exact ⟨δ / 2, half_pos hδ, fun p hp =>
        hsub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hp).trans_lt (half_lt_self hδ)))⟩
    choose ε hε hsub using hball
    let O (c : K n) := Metric.ball (c : Vec 2) (ε c)
    have hcov : K n ⊆ ⋃ c, O c := fun p hp =>
      Set.mem_iUnion.mpr ⟨⟨p, hp⟩, Metric.mem_ball_self (hε ⟨p, hp⟩)⟩
    obtain ⟨F, hF⟩ := (hK n).elim_finite_subcover O (fun _ => Metric.isOpen_ball) hcov
    have hball_ae (c : ↥F) : ∀ᵐ p ∂(volume : Measure (Vec 2)),
        p ∈ O c.val → (v.val t) p = 0 := by
      let U : Opens (Vec 2) := ⟨O c.val, Metric.isOpen_ball⟩
      let H := Metric.closedBall (c.val : Vec 2) (ε c.val)
      exact (ae_restrict_iff' U.isOpen.measurableSet).mp
        (succ_component_zero_on_open A v hv z hz u hut hus hu i a U H
          (isCompact_closedBall _ _) (hsub c.val) Metric.ball_subset_closedBall)
    filter_upwards [ae_all_iff.mpr hball_ae] with p hp hpK
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hF hpK)
    obtain ⟨hcF, hpc⟩ := Set.mem_iUnion.mp hc
    exact hp ⟨c, hcF⟩ hpc
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr hlocal, ae_eq_zero_off_integrationCell_hmTangentSobolev A v.property t,
    Lp.coeFn_zero (Vec 3) (2 : ℝ≥0∞) (volume : Measure (Vec 2))]
    with p hp hout hzero
  rw [hzero]
  by_cases hcell : p ∈ A.integrationCell i
  · have hsource : p ∈ S := hcell.1
    obtain ⟨n, hn⟩ := hcover p hsource
    exact hp n hn
  · exact hout hcell

/-- Forgetting the top covariant jet order is injective on the spherical smooth-jet completion. -/
theorem lowerHmTangentSobolevCLM_succ_injective {s : ℕ} (A : LinkAtlas 2 hmSphere) :
    Function.Injective (lowerHmTangentSobolevCLM A (Nat.le_succ s)) := by
  classical
  let R := lowerHmTangentSobolevCLM A (Nat.le_succ s)
  apply R.toLinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have hvR : R v = 0 := LinearMap.mem_ker.mp hv
  have hvcl : v.val ∈ closure (hmSmoothTangentJets A (s + 1)) := by
    have h : v.val ∈ closure
        ((Submodule.span ℝ (hmSmoothTangentJets A (s + 1)) :
          Submodule ℝ (LinkJetL2 A (s + 1))) : Set (LinkJetL2 A (s + 1))) := v.property
    rwa [span_hmSmoothTangentJets_eq A (s + 1)] at h
  obtain ⟨y, hy, hylim⟩ := mem_closure_iff_seq_limit.mp hvcl
  let z (n : ℕ) : ↥(hmTangentSobolevSubspace A (s + 1)) :=
    ⟨y n, subset_closure (Submodule.subset_span (hy n))⟩
  have hyFields := hy
  choose u hut hus hu using hyFields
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
      exact succ_component_zero A v hvR z hz u hut hus hu i a
    · let tLower : LinkJetIndex A s := ⟨⟨j, by omega⟩, i, a⟩
      have h := congrArg (fun w : ↥(hmTangentSobolevSubspace A s) => w.val tLower) hvR
      change v.val ⟨⟨j, hj⟩, i, a⟩ = (0 : LinkJetL2 A s) tLower at h
      simpa only [PiLp.zero_apply] using h
  have hvzero : v = 0 := Subtype.ext hvval
  rw [hvzero]
  exact (⊥ : Submodule ℝ (↥(hmTangentSobolevSubspace A (s + 1)))).zero_mem


/-- A completed tangent Sobolev section is already determined by any lower jet order. -/
theorem lowerHmTangentSobolevCLM_injective {r s : ℕ} (A : LinkAtlas 2 hmSphere)
    (h : r ≤ s) : Function.Injective (lowerHmTangentSobolevCLM A h) := by
  refine Nat.le_induction ?_ (fun t hrt ih => ?_) s h
  · have hid (u : ↥(hmTangentSobolevSubspace A r)) :
        lowerHmTangentSobolevCLM A le_rfl u = u := by
      apply Subtype.ext
      rw [lowerHmTangentSobolevCLM_val]
      ext1 j
      rcases j with ⟨⟨j, hj⟩, i, a⟩
      rfl
    intro u v huv
    rwa [hid, hid] at huv
  · have hcomp (u : ↥(hmTangentSobolevSubspace A (t + 1))) :
        lowerHmTangentSobolevCLM A hrt (lowerHmTangentSobolevCLM A (Nat.le_succ t) u) =
          lowerHmTangentSobolevCLM A (hrt.trans (Nat.le_succ t)) u := by
      apply Subtype.ext
      simp only [lowerHmTangentSobolevCLM_val, hmLowerJet_lowerHmLowerJet]
    intro u v huv
    apply lowerHmTangentSobolevCLM_succ_injective A
    apply ih
    rwa [hcomp, hcomp]

/-- The high Sobolev section is determined by any lower-order jet, in particular its value. -/
theorem lowerHmSobolevCLM_injective {r s : ℕ} (A : LinkAtlas 2 hmSphere) (h : r ≤ s) :
    Function.Injective (lowerHmSobolevCLM A h) := by
  intro u v huv
  apply Subtype.ext
  let u' : ↥(hmTangentSobolevSubspace A s) := ⟨u.val, u.property.1⟩
  let v' : ↥(hmTangentSobolevSubspace A s) := ⟨v.val, v.property.1⟩
  have h' : lowerHmTangentSobolevCLM A h u' = lowerHmTangentSobolevCLM A h v' := by
    apply Subtype.ext
    simp only [lowerHmTangentSobolevCLM_val, u', v']
    simpa only [lowerHmSobolevCLM_val] using congrArg Subtype.val huv
  exact congrArg (fun w : ↥(hmTangentSobolevSubspace A s) => w.val)
    (lowerHmTangentSobolevCLM_injective A h h')

end

end Schauder
