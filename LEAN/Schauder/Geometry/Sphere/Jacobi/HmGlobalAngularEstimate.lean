import Schauder.Geometry.Sphere.Jacobi.HmAngularChartCutoff
import Schauder.Geometry.Sphere.Jacobi.HmAngularChartUpperBound
import Schauder.Geometry.Sphere.Sobolev.HmChartCutoffSobolevLower
import Schauder.Geometry.Sphere.Sobolev.HmChartFrameEnergy
import Schauder.Geometry.Link.Charts.LinkCompactChartCover

/-! The global shifted elliptic estimate for smooth tangent fields of the round sphere. -/

namespace Schauder

open MeasureTheory Filter Set Metric TauCeti TopologicalSpace
open scoped SchwartzMap ENNReal Topology BesselPotentialSpace ContDiff InnerProductSpace

open private smooth_chartPartial from Schauder.Geometry.Link.Jets.LinkCompactAllOrderJetComparison

noncomputable section

/-- The chart value of the shifted rough Laplacian `shift - Δ^∇`. -/
def hmShiftedAngularAt (A : LinkAtlas 2 hmSphere) (shift : ℝ) (u : SmoothHmTangentSection A)
    (i : Fin A.count) (p : (A.param i).source) : Vec 3 :=
  shift • u.val (A.param i p.val) -
    ∑ I : Fin 2 → Fin 2, (linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) •
      hmChartJet (A.param i) u.val 2 p.val I

theorem LinkAtlas.hmShiftedAngularAt_eq_frame_trace (A : LinkAtlas 2 hmSphere)
    (shift : ℝ) (u : SmoothHmTangentSection A) (i : Fin A.count) (p : (A.param i).source) :
    hmShiftedAngularAt A shift u i p = shift • u.val (A.param i p.val) -
      ∑ a : Fin 3, hmTangentFrameJet (A.param i) u.val 2 (fun _ => a) p.val := by
  unfold hmShiftedAngularAt
  congr 1
  unfold hmTangentFrameJet
  simp only [Fin.prod_univ_two]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← Finset.sum_smul, A.sum_projectedChartCoeff_mul p.property (I 0) (I 1)]

/-- The smooth tangent core is preserved by the shifted rough Laplacian. -/
theorem LinkAtlas.exists_hmShiftedAngular_smoothSection (A : LinkAtlas 2 hmSphere)
    (shift : ℝ) (u : SmoothHmTangentSection A) :
    ∃ v : SmoothHmTangentSection A, ∀ (i : Fin A.count) (p : (A.param i).source),
      v.val (A.param i p.val) = hmShiftedAngularAt A shift u i p := by
  choose W _ hW using fun a : Fin 3 =>
    A.exists_continuous_hmTangentFrameJet u.val u.property.1 u.property.2 2 (fun _ => a)
  let V (θ : hmSphere) := shift • u.val θ - ∑ a, W a θ
  have hV (i : Fin A.count) (p : (A.param i).source) : V (A.param i p.val) = hmShiftedAngularAt A shift u i p := by
    rw [A.hmShiftedAngularAt_eq_frame_trace]
    simp only [V, hW _ i p.val p.property]
  have htan (θ : hmSphere) : ⟪V θ, θ.val⟫_ℝ = 0 := by
    obtain ⟨i, hi⟩ := A.covers θ
    let p : (A.param i).source := ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
    have hθ : A.param i p.val = θ := (A.param i).right_inv hi
    rw [← hθ, hV i p, hmShiftedAngularAt]
    simp only [inner_sub_left, real_inner_smul_left, sum_inner, u.property.1, mul_zero,
      hmChartJet_inner_radial _ u.val u.property.1, Finset.sum_const_zero, sub_zero]
  have hsm (i : Fin A.count) (m : ℕ) :
      ContDiffOn ℝ m (fun p => V (A.param i p)) (A.param i).source := by
    let x := A.param i
    let F (q : Vec 2) := u.val (x q)
    let b := hmShiftedAngularChartLowerCoefficient A i shift
    have hF : ContDiffOn ℝ ∞ F x.source := contDiffOn_infty.mpr (u.property.2 i)
    have hD (a : Fin 2) := smooth_chartPartial x.open_source hF a
    have hH (a b : Fin 2) := smooth_chartPartial x.open_source (hD b) a
    have hg (a b : Fin 2) : ContDiffOn ℝ ∞ (fun p => (linkChartMetric x p)⁻¹ a b) x.source := by
      rw [contDiffOn_infty]
      intro s p hp
      exact (A.contDiffAt_chartMetric_inv hp s a b).contDiffWithinAt
    have hbs (j : Option (Fin 2)) := A.contDiffOn_hmShiftedAngularChartLowerCoefficient i shift j
    have htop : ContDiffOn ℝ ∞ (fun q => ∑ I : Fin 2 → Fin 2,
        -(linkChartMetric x q)⁻¹ (I 0) (I 1) • chartPartial (I 0) (chartPartial (I 1) F) q) x.source :=
      ContDiffOn.sum fun I _ => (hg (I 0) (I 1)).neg.smul (hH (I 0) (I 1))
    have hfirst : ContDiffOn ℝ ∞ (fun q => ∑ c, b (.some c) q (chartPartial c F q)) x.source :=
      ContDiffOn.sum fun c _ => (hbs (.some c)).clm_apply (hD c)
    apply ((contDiffOn_infty.mp ((htop.add hfirst).add ((hbs .none).clm_apply hF))) m).congr
    intro q hq
    exact (hV i ⟨q, hq⟩).trans (A.hmShiftedAngular_eq_chart_differential_operator
      u.val u.property.1 u.property.2 i hq shift)
  exact ⟨⟨V, htan, hsm⟩, hV⟩

private theorem exists_chart_patch_hmAngular_energy_bound (A : LinkAtlas 2 hmSphere)
    (shift : ℝ) (m : ℕ) (i : Fin A.count) (x : Vec 2) {r : ℝ} (hr : 0 < r)
    (hsource : closedBall x (8 * r) ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : SmoothHmTangentSection A)
      (hImage : ∀ p : (A.param i).source, v.val (A.param i p.val) = hmShiftedAngularAt A shift u i p)
      (U : LinkJetL2 A 0) (V : LinkJetL2 A m),
      (∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec 2)), (U t) p = hmWeightedJet A u.val t p) →
      (∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec 2)), (V t) p = hmWeightedJet A v.val t p) →
      (∑ j : Fin (m + 2 + 1), ∑ a : Fin j.val → Fin 3,
        ∫⁻ p in ball x r, ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
          ‖hmTangentFrameJet (A.param i) u.val j.val a p‖ ^ 2) ∂(volume : Measure (Vec 2))) ≤
        ENNReal.ofReal (C * (‖V‖ + ‖U‖) ^ 2) := by
  let K := closedBall x (8 * r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨φ, ψ, χ, hφone, _, hφ, hψeq, hχeq, hnear, hχone, _⟩ :=
    exists_nested_schwartz_chart_cutoffs x hr
  have hψ : tsupport ψ ⊆ closedBall x (4 * r) := hψeq.subset
  have hψK : tsupport ψ ⊆ K := hψ.trans (closedBall_subset_closedBall (by linarith))
  have hχK : tsupport χ ⊆ K := hχeq.subset.trans (closedBall_subset_closedBall (by linarith))
  have hχ : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [hχeq]
    exact isCompact_closedBall _ _
  have hball : ball x r ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have ht : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
  obtain ⟨L, hL, hlocal⟩ := A.exists_hmShiftedAngular_chart_cutoff_estimate
    i shift (by linarith : 0 < 4 * r) (by linarith : 4 * r < 8 * r) hsource
    φ ψ χ hφ hψ hnear hχ (hχK.trans hsource) hχone ((m + 2 : ℕ) : ℝ) ht
  obtain ⟨C₀, hC₀, hzero⟩ := A.exists_norm_sobolev_tangentSection_chart_cutoff_le i 0 hK hsource χ hχK
  obtain ⟨C₁, hC₁, hdata⟩ := A.exists_norm_sobolev_tangentSection_chart_cutoff_le i m hK hsource ψ hψK
  obtain ⟨B, hB, hlower⟩ := A.exists_hm_weighted_frame_energy_le_schwartz_chart_norm i (m + 2) hK hsource
  let D := L * (C₁ + C₀)
  refine ⟨B * D ^ 2, mul_nonneg hB (sq_nonneg _), ?_⟩
  intro u v hImage U V hU hV
  obtain ⟨a, b, z, ha, hz, hb, hb0, hestimate⟩ := hlocal u
  have hgerm (p : Vec 2) (hp : p ∈ ball x r) :
      (⇑z : Vec 2 → ComplexVec 3) =ᶠ[𝓝 p] fun q => euclideanOfReal (u.val (A.param i q)) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    rw [hz q, hφone q (ball_subset_closedBall hq), one_smul]
  have hb' (y : Vec 2) : b y = ψ y • euclideanOfReal (v.val (A.param i y)) := by
    by_cases hy : y ∈ (A.param i).source
    · rw [hb y hy, hImage ⟨y, hy⟩]
      rfl
    · have hys : y ∉ tsupport ψ := fun hh => hy (hsource (hψK hh))
      rw [hb0 y hys, image_eq_zero_of_notMem_tsupport hys, zero_smul]
  have hOUT := hdata v V hV b hb'
  have hIN := hzero u U hU a ha
  have hd : (((m + 2 : ℕ) : ℝ) - (2 : ℝ)) = (m : ℝ) := by norm_num only [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right]
  rw [hd] at hestimate
  have hhi : ‖SchwartzMap.toBesselPotentialSpaceCLM ((m + 2 : ℕ) : ℝ) 2 z‖ ≤ D * (‖V‖ + ‖U‖) := calc
    _ ≤ L * (C₁ * ‖V‖ + C₀ * ‖U‖) :=
      hestimate.trans (mul_le_mul_of_nonneg_left (add_le_add hOUT hIN) hL)
    _ ≤ L * ((C₁ + C₀) * ‖V‖ + (C₁ + C₀) * ‖U‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₀) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (norm_nonneg _))) hL
    _ = _ := by dsimp only [D]; ring
  refine (hlower u z measurableSet_ball hball hgerm).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ B * (D * (‖V‖ + ‖U‖)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hhi 2) hB
    _ = _ := by ring

/-- The global higher-order rough elliptic estimate in the actual sphere jets. -/
theorem LinkAtlas.exists_global_hmShiftedAngular_elliptic_estimate (A : LinkAtlas 2 hmSphere)
    (shift : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : SmoothHmTangentSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source), v.val (A.param i p.val) = hmShiftedAngularAt A shift u i p) →
      ‖smoothHmTangentSobolev A u.val u.property.1 u.property.2 (m + 2)‖ ≤ C *
        (‖smoothHmTangentSobolev A v.val v.property.1 v.property.2 m‖ +
          ‖smoothHmTangentSobolev A u.val u.property.1 u.property.2 0‖) := by
  obtain ⟨k, i, x, r, hCharts, hCover⟩ :=
    A.exists_finite_precompact_chart_ball_cover (by norm_num : (1 : ℝ) ≤ 8)
  have hBall (b : Fin k) : ball (x b) (r b) ⊆ (A.param (i b)).source :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith [(hCharts b).1]))).trans (hCharts b).2
  choose B hB hPatch using fun b : Fin k =>
    exists_chart_patch_hmAngular_energy_bound A shift m (i b) (x b) (hCharts b).1 (hCharts b).2
  let Csq := ∑ b : Fin k, B b
  have hCsq : 0 ≤ Csq := Finset.sum_nonneg fun b _ => hB b
  refine ⟨Real.sqrt Csq, Real.sqrt_nonneg _, ?_⟩
  intro u v hImage
  let U := smoothHmTangentSobolev A u.val u.property.1 u.property.2
  let V := smoothHmTangentSobolev A v.val v.property.1 v.property.2
  let G : ℝ := ‖(V m).val‖ + ‖(U 0).val‖
  have hG : 0 ≤ G := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hU (s : ℕ) (t : LinkJetIndex A s) := ae_smoothHmTangentSobolev A u.val u.property.1 u.property.2 t
  have hV (s : ℕ) (t : LinkJetIndex A s) := ae_smoothHmTangentSobolev A v.val v.property.1 v.property.2 t
  have hcoverBound := A.ofReal_norm_sq_hmSmoothTangentJet_le_sum_chart_ball_energies
    u.val u.property.1 u.property.2 (U (m + 2)).val (hU (m + 2)) i x r hBall hCover
  have hsq : ENNReal.ofReal (‖(U (m + 2)).val‖ ^ 2) ≤ ENNReal.ofReal (Csq * G ^ 2) := by
    refine hcoverBound.trans ((Finset.sum_le_sum fun b _ =>
      hPatch b u v (hImage (i b)) (U 0).val (V m).val (hU 0) (hV m)).trans ?_)
    unfold Csq
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hB b) (sq_nonneg G))]
  change ‖(U (m + 2)).val‖ ≤ Real.sqrt Csq * G
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hG)).mp
  rw [mul_pow, Real.sq_sqrt hCsq]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCsq (sq_nonneg G))).mp hsq

private theorem exists_chart_patch_hmAngular_energy_upper (A : LinkAtlas 2 hmSphere)
    (shift : ℝ) (m : ℕ) (i : Fin A.count) (x : Vec 2) {r : ℝ} (hr : 0 < r)
    (hsource : closedBall x (8 * r) ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : SmoothHmTangentSection A)
      (hImage : ∀ p : (A.param i).source, v.val (A.param i p.val) = hmShiftedAngularAt A shift u i p)
      (U : LinkJetL2 A (m + 2)),
      (∀ t : LinkJetIndex A (m + 2), ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (U t) p = hmWeightedJet A u.val t p) →
      (∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 3,
        ∫⁻ p in ball x r, ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
          ‖hmTangentFrameJet (A.param i) v.val j.val a p‖ ^ 2) ∂(volume : Measure (Vec 2))) ≤
        ENNReal.ofReal (C * ‖U‖ ^ 2) := by
  let K := closedBall x (8 * r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨φ, ψ, _, hφone, hφeq, hφ, hψeq, _, hnear, _, _⟩ := exists_nested_schwartz_chart_cutoffs x hr
  have hφK : tsupport φ ⊆ K := hφeq.subset.trans (closedBall_subset_closedBall (by linarith))
  have hψK : tsupport ψ ⊆ K := hψeq.subset.trans (closedBall_subset_closedBall (by linarith))
  have hψ : HasCompactSupport ψ := by
    change IsCompact (tsupport ψ)
    rw [hψeq]
    exact isCompact_closedBall _ _
  have hball : ball x r ⊆ K := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  obtain ⟨D, hD, hop⟩ := A.exists_norm_hmShiftedAngular_chart_cutoff_le i shift m φ hφ (hφK.trans hsource)
  obtain ⟨C, _, hinput⟩ := A.exists_norm_sobolev_tangentSection_chart_cutoff_le i (m + 2) hK hsource ψ hψK
  obtain ⟨B, hB, houtput⟩ := A.exists_hm_weighted_frame_energy_le_schwartz_chart_norm i m hK hsource
  refine ⟨B * (D * C) ^ 2, mul_nonneg hB (sq_nonneg _), ?_⟩
  intro u v hImage U hU
  obtain ⟨z, hz⟩ := A.exists_schwartz_tangentSection_chart_cutoff i u ψ hψ (hψK.trans hsource)
  have heq (p : Vec 2) (hp : p ∈ tsupport φ) :
      (⇑z : Vec 2 → ComplexVec 3) =ᶠ[𝓝 p] fun q => euclideanOfReal (u.val (A.param i q)) := by
    filter_upwards [hnear.filter_mono (nhds_le_nhdsSet hp)] with q hq
    rw [hz q, hq.1, one_smul]
  obtain ⟨w, hw, hbound⟩ := hop u z heq
  have hgerm (p : Vec 2) (hp : p ∈ ball x r) :
      (⇑w : Vec 2 → ComplexVec 3) =ᶠ[𝓝 p] fun q => euclideanOfReal (v.val (A.param i q)) := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    have hq' := hsource (hball hq)
    have hi := hImage ⟨q, hq'⟩
    rw [hmShiftedAngularAt] at hi
    rw [hw q hq', ← hi, hφone q (ball_subset_closedBall hq), one_smul]
  have hnorm : ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 w‖ ≤ (D * C) * ‖U‖ :=
    hbound.trans (by simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (hinput u U hU z hz) hD)
  refine (houtput v w measurableSet_ball hball hgerm).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ B * ((D * C) * ‖U‖) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) hB
    _ = _ := by rw [mul_pow, mul_assoc]

/-- The smooth shifted tangent angular operator is bounded between the
geometric Sobolev spaces two orders apart. -/
theorem LinkAtlas.exists_global_hmShiftedAngular_norm_le (A : LinkAtlas 2 hmSphere)
    (shift : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : SmoothHmTangentSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source), v.val (A.param i p.val) = hmShiftedAngularAt A shift u i p) →
      ‖smoothHmTangentSobolev A v.val v.property.1 v.property.2 m‖ ≤
        C * ‖smoothHmTangentSobolev A u.val u.property.1 u.property.2 (m + 2)‖ := by
  obtain ⟨k, i, x, r, hCharts, hCover⟩ :=
    A.exists_finite_precompact_chart_ball_cover (by norm_num : (1 : ℝ) ≤ 8)
  have hBall (b : Fin k) : ball (x b) (r b) ⊆ (A.param (i b)).source :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith [(hCharts b).1]))).trans (hCharts b).2
  choose B hB hPatch using fun b : Fin k =>
    exists_chart_patch_hmAngular_energy_upper A shift m (i b) (x b) (hCharts b).1 (hCharts b).2
  let Csq := ∑ b : Fin k, B b
  have hCsq : 0 ≤ Csq := Finset.sum_nonneg fun b _ => hB b
  refine ⟨Real.sqrt Csq, Real.sqrt_nonneg _, ?_⟩
  intro u v hImage
  let U := (smoothHmTangentSobolev A u.val u.property.1 u.property.2 (m + 2)).val
  let V := (smoothHmTangentSobolev A v.val v.property.1 v.property.2 m).val
  have hU := ae_smoothHmTangentSobolev A u.val u.property.1 u.property.2 (s := m + 2)
  have hV := ae_smoothHmTangentSobolev A v.val v.property.1 v.property.2 (s := m)
  have hcoverBound := A.ofReal_norm_sq_hmSmoothTangentJet_le_sum_chart_ball_energies
    v.val v.property.1 v.property.2 V hV i x r hBall hCover
  have hsq : ENNReal.ofReal (‖V‖ ^ 2) ≤ ENNReal.ofReal (Csq * ‖U‖ ^ 2) := by
    refine hcoverBound.trans ((Finset.sum_le_sum fun b _ =>
      hPatch b u v (hImage (i b)) U hU).trans ?_)
    unfold Csq
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hB b) (sq_nonneg ‖U‖))]
  change ‖V‖ ≤ Real.sqrt Csq * ‖U‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hCsq]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCsq (sq_nonneg _))).mp hsq

private def rechartSmoothHmTangentSection (A B : LinkAtlas 2 hmSphere) (u : SmoothHmTangentSection A) :
    SmoothHmTangentSection B :=
  ⟨u.val, u.property.1, A.contDiffOn_hmSmoothTangentField_other_atlas B u.val u.property.2⟩

set_option maxHeartbeats 1200000 in
/-- The round sphere's shifted elliptic estimates have constants that work
for every regular sphere atlas. -/
theorem exists_uniform_hmShiftedAngular_estimates (shift : ℝ) (m : ℕ) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ (A : LinkAtlas 2 hmSphere) (u v : SmoothHmTangentSection A),
      (∀ (i : Fin A.count) (p : (A.param i).source), v.val (A.param i p.val) = hmShiftedAngularAt A shift u i p) →
      (‖smoothHmTangentSobolev A u.val u.property.1 u.property.2 (m + 2)‖ ≤ C *
        (‖smoothHmTangentSobolev A v.val v.property.1 v.property.2 m‖ +
          ‖smoothHmTangentSobolev A u.val u.property.1 u.property.2 0‖)) ∧
      (‖smoothHmTangentSobolev A v.val v.property.1 v.property.2 m‖ ≤
        D * ‖smoothHmTangentSobolev A u.val u.property.1 u.property.2 (m + 2)‖) := by
  classical
  by_cases hA : Nonempty (LinkAtlas 2 hmSphere)
  · obtain ⟨B⟩ := hA
    obtain ⟨C, hC, hCB⟩ := B.exists_global_hmShiftedAngular_elliptic_estimate shift m
    obtain ⟨D, hD, hDB⟩ := B.exists_global_hmShiftedAngular_norm_le shift m
    refine ⟨C, D, hC, hD, ?_⟩
    intro A u v hImage
    let uB := rechartSmoothHmTangentSection A B u
    let vB := rechartSmoothHmTangentSection A B v
    have hImageB (j : Fin B.count) (q : (B.param j).source) :
        vB.val (B.param j q.val) = hmShiftedAngularAt B shift uB j q := by
      let θ : hmSphere := B.param j q.val
      obtain ⟨i, hi⟩ := A.covers θ
      let p : (A.param i).source := ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
      have he : A.param i p.val = B.param j q.val := (A.param i).right_inv hi
      calc
        _ = v.val (A.param i p.val) := congrArg v.val he.symm
        _ = _ := hImage i p
        _ = _ := by
          rw [A.hmShiftedAngularAt_eq_frame_trace, B.hmShiftedAngularAt_eq_frame_trace]
          change shift • u.val (A.param i p.val) - _ = shift • u.val (B.param j q.val) - _
          rw [he]
          exact congrArg (fun z : Vec 3 => shift • u.val (B.param j q.val) - z)
            (Finset.sum_congr rfl fun a _ => A.hmTangentFrameJet_eq_for_other_atlas B
              u.val u.property.1 u.property.2 i j p.property q.property he 2 (fun _ => a))
    have hnorm (w : SmoothHmTangentSection A) (j : ℕ) :
        let wB := rechartSmoothHmTangentSection A B w
        ‖smoothHmTangentSobolev A w.val w.property.1 w.property.2 j‖ =
          ‖smoothHmTangentSobolev B wB.val wB.property.1 wB.property.2 j‖ := by
      intro wB
      change ‖(smoothHmTangentSobolev A w.val w.property.1 w.property.2 j).val‖ =
        ‖(smoothHmTangentSobolev B wB.val wB.property.1 wB.property.2 j).val‖
      exact A.norm_hmSmoothTangentJet_eq_for_other_atlas B w.val w.property.1 w.property.2 _ _
        (ae_smoothHmTangentSobolev A w.val w.property.1 w.property.2)
        (ae_smoothHmTangentSobolev B wB.val wB.property.1 wB.property.2)
    rw [hnorm u (m + 2), hnorm v m, hnorm u 0]
    exact ⟨hCB uB vB hImageB, hDB uB vB hImageB⟩
  · exact ⟨0, 0, le_rfl, le_rfl, fun A => (hA ⟨A⟩).elim⟩

end

end Schauder
