import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevLower
import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevUpper
import Schauder.Geometry.Link.Sobolev.LinkChartFrameEnergy
import Schauder.Geometry.Link.Charts.LinkCompactChartCover
import Schauder.Geometry.Link.Sobolev.LinkCoherentSmoothSobolevJets
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiSection
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartSymbol
import Schauder.Geometry.Link.Jets.LinkJetNormIdentity

/-! The global geometric a priori estimate on the smooth normal core. -/

namespace Schauder

open MeasureTheory Filter Set Metric
open scoped SchwartzMap ENNReal Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem exists_chart_patch_shiftedJacobi_energy_bound (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (m : ℕ)
    (i : Fin A.count) (x : Vec l) {r : ℝ} (hr : 0 < r)
    (hsource : closedBall x (8 * r) ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : SmoothNormalSection A)
      (_hJacobi : ∀ (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p)
      (U : LinkJetL2 A 0) (V : LinkJetL2 A m)
      (_hU : ∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (U t) p = weightedJetComponent A u t p)
      (_hV : ∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (V t) p = weightedJetComponent A v t p),
      (∑ j : Fin (m + 2 + 1), ∑ a : Fin j.val → Fin d,
        ∫⁻ p in ball x r, ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
          ‖linkFrameJet (A.param i) u.val j.val a p‖ ^ 2) ∂(volume : Measure (Vec l))) ≤
        ENNReal.ofReal (C * (‖V‖ + ‖U‖) ^ 2) := by
  let K := closedBall x (8 * r)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨φ, ψ, χ, hφone, _, hφ, hψeq, hχeq, hnear, hχone, _⟩ :=
    exists_nested_schwartz_chart_cutoffs x hr
  have hψ : tsupport ψ ⊆ closedBall x (4 * r) := hψeq.subset
  have hψK : tsupport ψ ⊆ K :=
    hψ.trans (closedBall_subset_closedBall (by linarith))
  have hχK : tsupport χ ⊆ K :=
    hχeq.subset.trans (closedBall_subset_closedBall (by linarith))
  have hχ : HasCompactSupport χ := by
    change IsCompact (tsupport χ)
    rw [hχeq]
    exact isCompact_closedBall _ _
  have hball : ball x r ⊆ K :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have ht : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m + 2 by omega)
  obtain ⟨L, hL, hlocal⟩ := A.exists_shiftedJacobi_chart_cutoff_estimate
    hsphere i shift (by linarith : 0 < 4 * r) (by linarith : 4 * r < 8 * r) hsource
    φ ψ χ hφ hψ hnear hχ (hχK.trans hsource) hχone ((m + 2 : ℕ) : ℝ) ht
  obtain ⟨C₀, hC₀, hzero⟩ := A.exists_norm_sobolev_normalSection_chart_cutoff_le
    hsphere i 0 hK hsource χ hχK
  obtain ⟨C₁, hC₁, hdata⟩ := A.exists_norm_sobolev_normalSection_chart_cutoff_le
    hsphere i m hK hsource ψ hψK
  obtain ⟨B, hB, hlower⟩ := A.exists_weighted_frame_energy_le_schwartz_chart_norm
    hsphere i (m + 2) hK hsource
  let K₁ : ℝ := L * (C₁ + C₀)
  have hK₁ : 0 ≤ K₁ := mul_nonneg hL (add_nonneg hC₁ hC₀)
  refine ⟨B * K₁ ^ 2, mul_nonneg hB (sq_nonneg _), ?_⟩
  intro u v hJacobi U V hU hV
  obtain ⟨a, b, z, ha, hz, hb, hb0, hestimate⟩ := hlocal u
  have hgerm (p : Vec l) (hp : p ∈ ball x r) :
      (⇑z : Vec l → ComplexVec d) =ᶠ[𝓝 p]
        fun q => euclideanOfReal (u.val ((A.param i) q)).val := by
    filter_upwards [isOpen_ball.mem_nhds hp] with q hq
    rw [hz q, hφone q (ball_subset_closedBall hq), one_smul]
  have hb' (y : Vec l) : b y = ψ y • euclideanOfReal (v.val ((A.param i) y)).val := by
    by_cases hy : y ∈ (A.param i).source
    · rw [hb y hy, hJacobi ⟨y, hy⟩]
    · have hys : y ∉ tsupport ψ := fun hh => hy (hsource (hψK hh))
      rw [hb0 y hys, image_eq_zero_of_notMem_tsupport hys, zero_smul]
  have hOUT := hdata v V hV b hb'
  have hIN := hzero u U hU a ha
  have hd : (((m + 2 : ℕ) : ℝ) - (2 : ℝ)) = (m : ℝ) := by norm_num only [Nat.cast_add, Nat.cast_ofNat, add_sub_cancel_right]
  have heq := congrArg (fun t : ℝ => ‖SchwartzMap.toBesselPotentialSpaceCLM t 2 b‖) hd
  rw [heq] at hestimate
  have hhi : ‖SchwartzMap.toBesselPotentialSpaceCLM ((m + 2 : ℕ) : ℝ) 2 z‖ ≤
      K₁ * (‖V‖ + ‖U‖) := calc
    _ ≤ L * (C₁ * ‖V‖ + C₀ * ‖U‖) :=
      hestimate.trans (mul_le_mul_of_nonneg_left (add_le_add hOUT hIN) hL)
    _ ≤ L * ((C₁ + C₀) * ‖V‖ + (C₁ + C₀) * ‖U‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₀) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (norm_nonneg _))) hL
    _ = _ := by dsimp only [K₁]; ring
  refine (hlower u z measurableSet_ball hball hgerm).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ B * (K₁ * (‖V‖ + ‖U‖)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hhi 2) hB
    _ = _ := by ring

/-- The global elliptic estimate on the geometric link in its covariant
Sobolev norms. The right-hand side is represented by the actual smooth
shifted Jacobi image. -/
theorem LinkAtlas.exists_global_shiftedJacobi_elliptic_estimate
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u v : SmoothNormalSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      Real.sqrt (linkSobolevNormSq A (m + 2) u) ≤
        C * (Real.sqrt (linkSobolevNormSq A m v) + Real.sqrt (linkSobolevNormSq A 0 u)) := by
  obtain ⟨k, i, x, r, hCharts, hCover⟩ :=
    A.exists_finite_precompact_chart_ball_cover (by norm_num : (1 : ℝ) ≤ 8)
  have hBall (b : Fin k) : ball (x b) (r b) ⊆ (A.param (i b)).source :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith [(hCharts b).1]))).trans (hCharts b).2
  choose B hB hPatch using fun b : Fin k =>
    exists_chart_patch_shiftedJacobi_energy_bound A hsphere shift m (i b) (x b)
      (hCharts b).1 (hCharts b).2
  let Csq := ∑ b : Fin k, B b
  have hCsq : 0 ≤ Csq := Finset.sum_nonneg fun b _ => hB b
  refine ⟨Real.sqrt Csq, Real.sqrt_nonneg _, ?_⟩
  intro u v hJac
  obtain ⟨U, hU, _⟩ := exists_coherent_smoothLinkSobolev A hsphere u
  obtain ⟨V, hV, _⟩ := exists_coherent_smoothLinkSobolev A hsphere v
  let G : ℝ := ‖(V m).val‖ + ‖(U 0).val‖
  have hG : 0 ≤ G := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCoverBound := A.ofReal_norm_sq_smoothLinkJet_le_sum_chart_ball_energies hsphere
    u (U (m + 2)).val (hU (m + 2)) i x r hBall hCover
  have hsq : ENNReal.ofReal (‖(U (m + 2)).val‖ ^ 2) ≤ ENNReal.ofReal (Csq * G ^ 2) := by
    refine hCoverBound.trans ((Finset.sum_le_sum fun b _ =>
      hPatch b u v (hJac (i b)) (U 0).val (V m).val (hU 0) (hV m)).trans ?_)
    unfold Csq
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg (hB b) (sq_nonneg G))]
  have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hCsq (sq_nonneg G))).mp hsq
  have hnorm : ‖(U (m + 2)).val‖ ≤ Real.sqrt Csq * G := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hG)).mp
    rw [mul_pow, Real.sq_sqrt hCsq]
    exact hreal
  rw [← norm_sq_smoothLinkJet A u (U (m + 2)).val (hU (m + 2)),
    ← norm_sq_smoothLinkJet A v (V m).val (hV m),
    ← norm_sq_smoothLinkJet A u (U 0).val (hU 0)]
  simp only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hnorm

/-- Every smooth normal section has a smooth shifted Jacobi image to which
the global estimate applies. -/
theorem LinkAtlas.exists_shiftedJacobi_smoothSection_with_global_estimate
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothNormalSection A, ∃ v : SmoothNormalSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) ∧
      Real.sqrt (linkSobolevNormSq A (m + 2) u) ≤
        C * (Real.sqrt (linkSobolevNormSq A m v) + Real.sqrt (linkSobolevNormSq A 0 u)) := by
  obtain ⟨C, hC, hestimate⟩ := A.exists_global_shiftedJacobi_elliptic_estimate hsphere shift m
  refine ⟨C, hC, fun u => ?_⟩
  obtain ⟨v, hv⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift u
  exact ⟨v, hv, hestimate u v hv⟩

end

end Schauder
