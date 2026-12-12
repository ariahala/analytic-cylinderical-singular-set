import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionOperators
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJacobiCLM

/-!
# Angular Jacobi lifts under tangential convolution
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped BigOperators ContDiff

open private jacobi_pair_image_unique from Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJacobiCLM

private theorem map_tangentialConvolve_of_eqOn {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K)
    {R S : ℝ} (hfit : ℓ + R ≤ S) {u : Point n → E} {w : Point n → F}
    (hu : ContinuousOn u (cylinder n S))
    (hL : ∀ p ∈ cylinder n S, L (u p) = w p) {p : Point n} (hp : p ∈ cylinder n R) :
    L (tangentialConvolve ℓ K u p) = tangentialConvolve ℓ K w p := by
  unfold tangentialConvolve
  rw [← L.integral_comp_comm (integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu hp)]
  apply setIntegral_congr_fun measurableSet_closedBall
  intro a ha
  have ha' : ‖a‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  have hfit' : ‖a‖ + 1 * R ≤ S := by
    rw [one_mul]
    exact (add_le_add ha' (le_refl R)).trans hfit
  have hmem : spineRescale a 1 p ∈ cylinder n S :=
    mapsTo_spineRescale_cylinder a zero_lt_one hfit' hp
  change L (K a • u (spineRescale a 1 p)) = _
  rw [map_smul, hL _ hmem]

/-- If continuous data admit pointwise lifts in the angular Jacobi graph,
their tangential averages admit a lift in the same graph. -/
theorem tangentialConvolve_has_jacobi_lift
    {l d n s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K)
    {R S : ℝ} (hfit : ℓ + R ≤ S) {q g : Point n → LinkSobolev A s}
    (hq : ContinuousOn q (cylinder n S)) (hg : ContinuousOn g (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u (g p)) :
    ∀ p ∈ cylinder n R, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (tangentialConvolve ℓ K q p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u (tangentialConvolve ℓ K g p) := by
  classical
  let : CompleteSpace (LinkSobolev A (s + 2)) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A (s + 2) : Set (LinkJetL2 A (s + 2)))).completeSpace_coe
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  obtain ⟨J, C, hC, hJacobi, hEstimate⟩ := exists_unshifted_linkJacobiCLM A hsphere s
  let U (p : Point n) : LinkSobolev A (s + 2) :=
    if hp : p ∈ cylinder n S then Classical.choose (hEq p hp) else 0
  let L : LinkSobolev A (s + 2) →L[ℝ] LinkSobolev A s :=
    lowerLinkSobolevCLM A (show s ≤ s + 2 by omega)
  let L₀ : LinkSobolev A s →L[ℝ] LinkSobolev A 0 := lowerLinkSobolevCLM A (Nat.zero_le s)
  have hU (p : Point n) (hp : p ∈ cylinder n S) :
      agrees_at_lower_order A (show s ≤ s + 2 by omega) (U p) (q p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) (U p) (g p) := by
    simpa only [U, dif_pos hp] using Classical.choose_spec (hEq p hp)
  have hL (p : Point n) (hp : p ∈ cylinder n S) : L (U p) = q p :=
    (agrees_at_lower_order_iff A _ _ _).mp (hU p hp).1
  have hJ (p : Point n) (hp : p ∈ cylinder n S) : J (U p) = g p :=
    jacobi_pair_image_unique A hsphere (show 2 ≤ s + 2 by omega) (hJacobi (U p)) (hU p hp).2
  have hL₀ (p : Point n) (hp : p ∈ cylinder n S) :
      lowerLinkSobolevCLM A (Nat.zero_le (s + 2)) (U p) = L₀ (q p) := by
    rw [← hL p hp]
    apply Subtype.ext
    simp only [L₀, L, lowerLinkSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM]
  have hcontL₀ : ContinuousOn (fun p => L₀ (q p)) (cylinder n S) :=
    L₀.continuous.comp_continuousOn hq
  have hcontU : ContinuousOn U (cylinder n S) := by
    rw [Metric.continuousOn_iff]
    intro p hp ε hε
    have hC₁ : 0 < C + 1 := by positivity
    let b := ε / (2 * (C + 1))
    have hb : 0 < b := div_pos hε (mul_pos (by norm_num) hC₁)
    obtain ⟨δq, hδq, Hq⟩ := Metric.continuousOn_iff.mp hcontL₀ p hp b hb
    obtain ⟨δg, hδg, Hg⟩ := Metric.continuousOn_iff.mp hg p hp b hb
    refine ⟨min δq δg, lt_min hδq hδg, fun x hx hd => ?_⟩
    have h₁ := Hq x hx (hd.trans_le (min_le_left _ _))
    have h₂ := Hg x hx (hd.trans_le (min_le_right _ _))
    rw [dist_eq_norm] at h₁ h₂ ⊢
    calc
      ‖U x - U p‖ ≤ C * (‖g x - g p‖ + ‖L₀ (q x) - L₀ (q p)‖) := by
        simpa only [map_sub, hJ x hx, hJ p hp, hL₀ x hx, hL₀ p hp] using hEstimate (U x - U p)
      _ ≤ (C + 1) * (‖g x - g p‖ + ‖L₀ (q x) - L₀ (q p)‖) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (add_nonneg (norm_nonneg _) (norm_nonneg _))
      _ < (C + 1) * (b + b) := mul_lt_mul_of_pos_left (add_lt_add h₂ h₁) hC₁
      _ = ε := by dsimp only [b]; field_simp [hC₁.ne']; ring
  intro p hp
  let u := tangentialConvolve ℓ K U p
  have hLower : L u = tangentialConvolve ℓ K q p :=
    map_tangentialConvolve_of_eqOn L ℓ K hK hfit hcontU hL hp
  have hImage : J u = tangentialConvolve ℓ K g p :=
    map_tangentialConvolve_of_eqOn J ℓ K hK hfit hcontU hJ hp
  refine ⟨u, (agrees_at_lower_order_iff A _ _ _).mpr hLower, ?_⟩
  rw [← hImage]
  exact hJacobi u

private theorem continuousOn_translationOp_of_contDiffOn {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) {S : ℝ} {u : Point n → E}
    (hu : ContDiffOn ℝ 2 u (cylinder n S)) :
    ContinuousOn (translationOp k u) (cylinder n S) := by
  have hS : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have h₁ (v : Point n) : ContDiffOn ℝ 1 (dirDeriv v u) (cylinder n S) :=
    (hu.fderiv_of_isOpen hS (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have h₂ (v : Point n) : ContinuousOn (dirDeriv v (dirDeriv v u)) (cylinder n S) :=
    ((h₁ v).fderiv_of_isOpen hS (m := 0) (by norm_num)).continuousOn.clm_apply
      continuousOn_const
  have hcoef : ContinuousOn (fun p : Point n => ((k : ℝ) - 1) / p.1) (cylinder n S) :=
    continuousOn_const.div continuous_fst.continuousOn fun _ hp => hp.1.1.ne'
  have hrad := hcoef.smul (h₁ (radialDir n)).continuousOn
  have hsum := continuousOn_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => h₂ (tangentDir i)
  exact ((h₂ (radialDir n)).add hrad).add hsum

/-- The high-mode Jacobi equation keeps its angular Sobolev lift under
tangential convolution on a cylinder where the kernel fits. -/
theorem high_jacobi_equation_tangentialConvolve
    {l d n s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    (zH fH : Point n → LinkSobolev A s)
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n S))
    (hf : ContinuousOn fH (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • zH p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k zH p - fH p)) :
    ∀ p ∈ cylinder n R, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u
        (p.1⁻¹ • tangentialConvolve ℓ K zH p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k (tangentialConvolve ℓ K zH) p - tangentialConvolve ℓ K fH p) := by
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  intro p hp
  let q := fun x : Point n => x.1⁻¹ • zH x
  let g := fun x : Point n => x.1 • translationOp k zH x - fH x
  have hz : ContDiffOn ℝ 2 zH (cylinder n S) := by
    refine (contDiff_fst.contDiffOn.smul hq).congr ?_
    intro x hx
    change zH x = x.1 • (x.1⁻¹ • zH x)
    rw [smul_smul, mul_inv_cancel₀ hx.1.1.ne', one_smul]
  have hbase := continuousOn_translationOp_of_contDiffOn k hz
  have hbaseRad : ContinuousOn (fun x : Point n => x.1 • translationOp k zH x) (cylinder n S) :=
    continuous_fst.continuousOn.smul hbase
  have hg : ContinuousOn g (cylinder n S) := hbaseRad.sub hf
  obtain ⟨u, huL, huJ⟩ :=
    tangentialConvolve_has_jacobi_lift A hsphere ℓ K hK hfit hq.continuousOn hg hEq p hp
  have hqconv : tangentialConvolve ℓ K q p = p.1⁻¹ • tangentialConvolve ℓ K zH p :=
    tangentialConvolve_radial_smul ℓ K (fun r => r⁻¹) zH p
  have hgconv : tangentialConvolve ℓ K g p =
      p.1 • translationOp k (tangentialConvolve ℓ K zH) p - tangentialConvolve ℓ K fH p := by
    change tangentialConvolve ℓ K (fun x => x.1 • translationOp k zH x - fH x) p = _
    rw [tangentialConvolve_sub ℓ K hK hfit hbaseRad hf hp,
      tangentialConvolve_radial_smul ℓ K (fun r => r) (translationOp k zH) p,
      translationOp_tangentialConvolve k ℓ K hK hfit hz hp]
  exact ⟨u, hqconv ▸ huL, hgconv ▸ huJ⟩

end Schauder.Analyticity
