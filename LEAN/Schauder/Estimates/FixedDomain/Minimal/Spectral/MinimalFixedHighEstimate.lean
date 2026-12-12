import Schauder.Estimates.FixedDomain.Minimal.Spectral.MinimalFixedCylinderProjection
import Schauder.MinimalFixedEstimate
import Schauder.Proposition44GeometricProof
import Schauder.Proposition47Proof

/-! The superlinear and exceptional estimates on the fixed-domain high block. -/

namespace Schauder

open Set Metric
open scoped ContDiff NNReal ENNReal InnerProductSpace

open private superlinearEstimateAtExponent minimalLinkIndicialRoot
  from Schauder.SuperlinearEstimate
open private rCylGradient_comp_clm from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets
open private cylHolder_eq_of_eqOn from Schauder.Estimates.Exceptional.ExceptionalModeSum

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

private theorem cylSup_eq_of_eqOn_fixed {E : Type*} [NormedAddCommGroup E] {R : ℝ}
    {u v : Point n → E} (h : EqOn u v (cylinder n R)) : cylSup R u = cylSup R v := by
  unfold cylSup
  exact iSup_congr fun p => congrArg (fun x => ENNReal.ofReal ‖x‖) (h p.property)

private theorem complement_rCylGradient_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : Point n → E} {p : Point n} (hq : DifferentiableAt ℝ q p) (P : E →L[ℝ] E)
    (i : Fin (n + 1)) :
    rCylGradient ((ContinuousLinearMap.id ℝ E - P) ∘ q) p i +
      rCylGradient (P ∘ q) p i = rCylGradient q p i := by
  rw [rCylGradient_comp_clm _ hq, rCylGradient_comp_clm _ hq,
    sub_apply, ContinuousLinearMap.id_apply, sub_add_cancel]

private theorem is_high_link_section_smul (A : LinkAtlas l Γ) (k : ℕ)
    {s : ℕ} {u : LinkSobolev A s} (hu : is_high_link_section A k u) (c : ℝ) :
    is_high_link_section A k (c • u) := by
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) u) = _ at hu
  change linkHighProjection A k (lowerLinkJet A (Nat.zero_le s) (c • u)) = _
  have h : lowerLinkJet A (Nat.zero_le s) (c • u) = c • lowerLinkJet A (Nat.zero_le s) u := by
    rw [← lowerLinkSobolevCLM_val, map_smul, Submodule.coe_smul, lowerLinkSobolevCLM_val]
  rw [h, linkHighProjection_smul, hu]

private theorem add_minimal_fixed_high_estimates (A : LinkAtlas l Γ) {s : ℕ} (α : ℝ≥0)
    (q f z : Point n → LinkSobolev A s)
    (P : LinkSobolev A s →L[ℝ] LinkSobolev A s) (B Cplus Cminus : ℝ≥0)
    (hPB : ‖P‖ ≤ (B : ℝ)) (hq : ContDiffOn ℝ 2 q (cylinder n 1))
    (hZ : EqOn (fun p => p.1 • q p) z (cylinder n 1))
    (Qp Qe : Point n → LinkSobolev A (s + 2))
    (Gp Ge : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))) :
    let S := ContinuousLinearMap.id ℝ (LinkSobolev A s) - P
    let R : ℝ := 1 / 2
    ‖S‖ ≤ (B : ℝ) →
    (∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Qp p) ((S ∘ q) p)) →
    (∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Qe p) ((P ∘ q) p)) →
    (∀ p ∈ cylinder n R, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
      (Gp p) (rCylGradient (S ∘ q) p)) →
    (∀ p ∈ cylinder n R, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
      (Ge p) (rCylGradient (P ∘ q) p)) →
    (cylHolder α R Qp + cylHolder α R Gp + cylHolder α R (rSqCylHessian (S ∘ q)) ≤
      (Cplus : ℝ≥0∞) * (cylHolder α 1 (S ∘ f) + cylSup 1 (fun p => p.1 • (S ∘ q) p))) →
    (cylHolder α R Qe + cylHolder α R Ge + cylHolder α R (rSqCylHessian (P ∘ q)) ≤
      (Cminus : ℝ≥0∞) * (cylHolder α 1 (P ∘ f) + cylSup 1 (fun p => p.1 • (P ∘ q) p))) →
    ∃ (Q : Point n → LinkSobolev A (s + 2))
      (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
      (∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
      (∀ p ∈ cylinder n R,
        agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) ∧
      cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q) ≤
        (((Cplus + Cminus) * B : ℝ≥0) : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z) := by
  intro S R hSB hQp hQe hGp hGe hEp hEe
  have hdom : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hD : cylinder n R ⊆ cylinder n 1 :=
    Set.prod_mono (Ioo_subset_Ioo le_rfl (by norm_num [R])) (ball_subset_ball (by norm_num [R]))
  let M := cylHolder α 1 f + cylSup 1 z
  have hRight (T : LinkSobolev A s →L[ℝ] LinkSobolev A s) (hT : ‖T‖ ≤ (B : ℝ)) :
      cylHolder α 1 (T ∘ f) + cylSup 1 (fun p => p.1 • (T ∘ q) p) ≤
        (B : ℝ≥0∞) * M := by
    change _ ≤ (B : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z)
    rw [mul_add, ← cylSup_eq_of_eqOn_fixed hZ]
    exact add_le_add (cylHolder_comp_clm_le T hT α 1 f)
      (cylSup_radial_smul_comp_clm_le T hT 1 q)
  refine ⟨Qp + Qe, Gp + Ge, ?_, ?_, ?_⟩
  · intro p hp
    rw [agrees_at_lower_order_iff]
    change lowerLinkSobolevCLM A _ (Qp p + Qe p) = q p
    rw [map_add, (agrees_at_lower_order_iff A _ _ _).1 (hQp p hp),
      (agrees_at_lower_order_iff A _ _ _).1 (hQe p hp)]
    exact sub_add_cancel _ _
  · intro p hp i
    rw [agrees_at_lower_order_iff]
    change lowerLinkSobolevCLM A _ (Gp p i + Ge p i) = rCylGradient q p i
    rw [map_add, (agrees_at_lower_order_iff A _ _ _).1 (hGp p hp i),
      (agrees_at_lower_order_iff A _ _ _).1 (hGe p hp i)]
    exact complement_rCylGradient_apply
      ((hq.contDiffAt (hdom.mem_nhds (hD hp))).differentiableAt (by norm_num)) P i
  · have hH : EqOn (rSqCylHessian q) (rSqCylHessian (S ∘ q) + rSqCylHessian (P ∘ q))
        (cylinder n R) := fun p hp =>
      (rSqCylHessian_complementary_clm P (hq.contDiffAt (hdom.mem_nhds (hD hp)))).symm
    rw [cylHolder_eq_of_eqOn α R hH]
    refine (add_le_add (add_le_add (cylHolder_add_le α R Qp Qe) (cylHolder_add_le α R Gp Ge))
      (cylHolder_add_le α R _ _)).trans ?_
    rw [show (cylHolder α R Qp + cylHolder α R Qe) +
        (cylHolder α R Gp + cylHolder α R Ge) +
        (cylHolder α R (rSqCylHessian (S ∘ q)) + cylHolder α R (rSqCylHessian (P ∘ q))) =
        (cylHolder α R Qp + cylHolder α R Gp + cylHolder α R (rSqCylHessian (S ∘ q))) +
        (cylHolder α R Qe + cylHolder α R Ge + cylHolder α R (rSqCylHessian (P ∘ q))) by ac_rfl,
      ENNReal.coe_mul, ENNReal.coe_add, add_mul, add_mul]
    exact add_le_add (hEp.trans (by rw [mul_assoc]; exact mul_le_mul_right (hRight S hSB) _))
      (hEe.trans (by rw [mul_assoc]; exact mul_le_mul_right (hRight P hPB) _))

private theorem minimalFixed_norm_eq_one (A : LinkAtlas l Γ) (hA : is_minimal_cone_link A)
    (θ : Γ) : ‖θ.val‖ = 1 := by
  simpa only [dist_zero_right] using Metric.mem_sphere.mp (hA.1.2.1 θ.property)

private theorem exists_uniform_minimal_fixed_exceptional_basis
    (l m s : ℕ) (hl : 1 ≤ l) (Γ : Set (Vec (l + 1 + m))) :
    ∃ B : ℝ≥0, ∀ (A : LinkAtlas l Γ) (hA : is_minimal_cone_link A),
      let hsphere := minimalFixed_norm_eq_one A hA
      let k := l + 1
      ∃ (j : ℕ) (U : Fin j → SmoothNormalSection A) (μ : Fin j → ℝ),
        (∀ i, μ i < (k : ℝ) - 1) ∧ (∀ i, satisfies_link_eigen_equation A (μ i) (U i)) ∧
        Orthonormal ℝ (fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) ∧
        (Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) :
          Set (LinkJetL2 A 0)) = exceptionalLinkRange A k ∧
        ‖finiteLinkModeProjection A hsphere U s‖ ≤ (B : ℝ) ∧
        ‖ContinuousLinearMap.id ℝ (LinkSobolev A s) - finiteLinkModeProjection A hsphere U s‖ ≤
          (B : ℝ) := by
  classical
  let k := l + 1
  have hk : 2 ≤ k := by omega
  by_cases hmodel : ∃ A : LinkAtlas l Γ, is_minimal_cone_link A
  · obtain ⟨A₀, hA₀⟩ := hmodel
    have hsphere := minimalFixed_norm_eq_one A₀ hA₀
    obtain ⟨j, b, μ, hb, hbEig, hspan⟩ :=
      exists_orthonormal_span_subthreshold_eigenjets_orthogonal_translations A₀ hsphere k
    obtain ⟨U₀, hU₀, hrep⟩ :=
      exists_smooth_eigenmode_representatives A₀ hsphere b μ (fun i => (hbEig i).2.1)
    have hμ (i : Fin j) : μ i < (k : ℝ) - 1 := (hbEig i).1
    have hbEq : (fun i => (smoothLinkSobolev A₀ hsphere 0 (U₀ i)).val) = b := funext hrep
    have hbU₀ : Orthonormal ℝ (fun i => (smoothLinkSobolev A₀ hsphere 0 (U₀ i)).val) := by
      rwa [hbEq]
    have hbOrth (i : Fin j) (w : LinkJetL2 A₀ 0) (hw : w ∈ linkTranslationJets A₀) :
        ⟪(smoothLinkSobolev A₀ hsphere 0 (U₀ i)).val, w⟫_ℝ = 0 := by
      rw [hrep]
      exact (hbEig i).2.2 w hw
    have hbSpan : Submodule.span ℝ (range fun i => (smoothLinkSobolev A₀ hsphere 0 (U₀ i)).val) =
        Submodule.span ℝ {v | ∃ ν < (k : ℝ) - 1, v ∈ linkEigenJets A₀ ν ∧
          ∀ w ∈ linkTranslationJets A₀, ⟪v, w⟫_ℝ = 0} := by
      rwa [hbEq]
    let D : ℝ≥0 := ∑ i, ‖smoothLinkSobolev A₀ hsphere s (U₀ i)‖₊
    let B : ℝ≥0 := 1 + D
    refine ⟨B, ?_⟩
    intro A hA
    let U (i : Fin j) := A₀.rechartSmoothNormalSection A (U₀ i)
    obtain ⟨hbU, hU, _, hSpan⟩ :=
      A₀.exceptional_smooth_basis_rechart A hsphere k U₀ μ hbU₀ hμ hU₀ hbOrth hbSpan
    have hRange : (Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) :
        Set (LinkJetL2 A 0)) = exceptionalLinkRange A k :=
      (congrArg (fun S : Submodule ℝ (LinkJetL2 A 0) => (S : Set (LinkJetL2 A 0))) hSpan).trans
        (exceptionalLinkRange_eq_span_subthreshold_orthogonal_translations A k hk hA.1).symm
    have hNorm (i : Fin j) :
        ‖smoothLinkSobolev A hsphere s (U i)‖ = ‖smoothLinkSobolev A₀ hsphere s (U₀ i)‖ :=
      (A₀.norm_smoothLinkJet_eq_for_other_atlas A hsphere (U₀ i) _ _
        (ae_smoothLinkSobolev A₀ hsphere (U₀ i)) (ae_smoothLinkSobolev A hsphere (U i))).symm
    let P := finiteLinkModeProjection A hsphere U s
    have hP : ‖P‖ ≤ (D : ℝ) := by
      simpa only [hNorm, D, NNReal.coe_sum, coe_nnNorm] using
        norm_finiteLinkModeProjection_le A hsphere U s hbU
    have hPB : ‖P‖ ≤ (B : ℝ) := hP.trans (by
      change (D : ℝ) ≤ 1 + D
      linarith only [])
    have hSB : ‖ContinuousLinearMap.id ℝ (LinkSobolev A s) - P‖ ≤ (B : ℝ) := by
      change ‖ContinuousLinearMap.id ℝ (LinkSobolev A s) - P‖ ≤ 1 + (D : ℝ)
      have hId : ‖ContinuousLinearMap.id ℝ (LinkSobolev A s)‖ ≤ 1 :=
        ContinuousLinearMap.norm_id_le
      calc
        ‖ContinuousLinearMap.id ℝ (LinkSobolev A s) - P‖ ≤
            ‖ContinuousLinearMap.id ℝ (LinkSobolev A s)‖ + ‖P‖ :=
          norm_sub_le (ContinuousLinearMap.id ℝ (LinkSobolev A s)) P
        _ ≤ 1 + (D : ℝ) := add_le_add hId hP
    exact ⟨j, U, μ, hμ, hU, hbU, hRange, hPB, hSB⟩
  · exact ⟨0, fun A hA => (hmodel ⟨A, hA⟩).elim⟩

private def minimalFixedExceptionalCylinderEstimate (A : LinkAtlas l Γ)
    (k n s : ℕ) (hs₂ : 2 ≤ s) (α C : ℝ≥0) : Prop :=
    ∀ (q f : Point n → LinkSobolev A s),
      (∀ p ∈ cylinder n 1,
        lowerLinkJet A (Nat.zero_le s) (q p) ∈ exceptionalLinkRange A k) →
      ContDiffOn ℝ 2 q (cylinder n 1) →
      cylSup 1 q < ⊤ →
      (∀ p ∈ cylinder n 1, has_shifted_jacobi_value A k hs₂ (q p)
        (normalizedSuperlinearBase k q p - f p)) →
      cylHolder α 1 f < ⊤ →
      let R : ℝ := 1 / 2
      ∃ (Q : Point n → LinkSobolev A (s + 2))
        (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
        (∀ p ∈ cylinder n R,
          agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
        (∀ p ∈ cylinder n R,
          agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) ∧
        cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q) ≤
          (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 (fun p => p.1 • q p))

/-- Restrict the exceptional-mode estimate to its interior norm and use
its normalized equation, the same form as the superlinear estimate. -/
private theorem exists_minimal_fixed_exceptional_cylinder_estimate
    (k m n s : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m) (hn : 1 ≤ n) (hs₂ : 2 ≤ s)
    (hs : ((k : ℝ) - 1) / 2 + 2 < (s : ℝ)) (Γ : Set (Vec (k + m)))
    (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas (k - 1) Γ), is_minimal_cone_link A →
      minimalFixedExceptionalCylinderEstimate A k n s hs₂ α C := by
  obtain ⟨C, hC⟩ := proposition_4_7_proved k m hk hm Γ n s hn hs α hα hα₁
  refine ⟨C, ?_⟩
  intro A hA q f hEx hq hqB hEq hf
  have hD : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hEq' (p : Point n) (hp : p ∈ cylinder n 1) :
      has_shifted_jacobi_value A k hs₂ (q p)
        (p.1 • translationOp k (fun x => x.1 • q x) p - ((k : ℝ) - 1) • q p - f p) := by
    rw [radial_smul_translationOp_sub_eq_normalizedSuperlinearBase k
      (show p.1 ≠ 0 from (show 0 < p.1 from hp.1.1).ne')
      (hq.contDiffAt (hD.mem_nhds hp))]
    exact hEq p hp
  have hEstimate := hC A hA q f hEx hq hqB hEq' hf
  dsimp only at hEstimate ⊢
  obtain ⟨Q, G, hQ, hG, hBound, _⟩ := hEstimate
  refine ⟨Q, G, ?_, ?_, ?_⟩
  · intro p hp
    exact hQ p hp
  · intro p hp i
    exact hG p hp i
  · exact hBound

set_option maxHeartbeats 450000 in
/-- The high estimate in the cylinder and its lifted Sobolev orders.
The conical tensor blocks are constructed from these estimates. -/
theorem exists_minimal_fixed_high_estimate (l m n s : ℕ)
    (hl : 1 ≤ l) (hm : 1 ≤ m) (hn : 1 ≤ n) (hs : (l : ℝ) / 2 + 2 < (s : ℝ))
    (Γ : Set (Vec (l + 1 + m))) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (A : LinkAtlas l Γ), is_minimal_cone_link A →
      ∀ αsp : ℝ, is_spectral_exponent A (l + 1) αsp →
      (α : ℝ) < min 1 αsp →
      ∀ (z f : Point n → LinkSobolev A s),
        let q := fun p : Point n => p.1⁻¹ • z p
        (∀ p ∈ cylinder n 1, is_high_link_section A (l + 1) (z p)) →
        ContDiffOn ℝ 2 q (cylinder n 1) →
        cylSup 1 q < ⊤ →
        cylHolder α 1 f < ⊤ →
        (∀ p ∈ cylinder n 1, ∃ u : LinkSobolev A (s + 2),
          agrees_at_lower_order A (show s ≤ s + 2 by omega) u (q p) ∧
          has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
            (p.1 • translationOp (l + 1) z p - f p)) →
        ∃ (Q : Point n → LinkSobolev A (s + 2))
          (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
          (∀ p ∈ cylinder n (1 / 2),
            agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
          (∀ p ∈ cylinder n (1 / 2),
            agrees_array_at_lower_order A (show s ≤ s + 1 by omega) (G p) (rCylGradient q p)) ∧
          cylHolder α (1 / 2) Q + cylHolder α (1 / 2) G +
            cylHolder α (1 / 2) (rSqCylHessian q) ≤
              (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z) := by
  classical
  let k := l + 1
  have hs₂ : 2 ≤ s := by
    by_contra! h
    have hs' : (s : ℝ) < 2 := by exact_mod_cast h
    linarith only [Nat.cast_nonneg (α := ℝ) l, hs, hs']
  obtain ⟨B, hBasis⟩ := exists_uniform_minimal_fixed_exceptional_basis l m s hl Γ
  obtain ⟨Cplus, hplus⟩ :=
    proposition_4_4_geometric_proved l m hl hm Γ n s hn hs α hα
  have hk : 2 ≤ k := by omega
  have hs' : ((k : ℝ) - 1) / 2 + 2 < (s : ℝ) := by
    simpa only [k, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using hs
  obtain ⟨Cminus, hminus⟩ :=
    exists_minimal_fixed_exceptional_cylinder_estimate k m n s hk hm hn hs₂ hs' Γ α hα hα₁
  refine ⟨(Cplus + Cminus) * B, ?_⟩
  intro A hA αsp hsp hαsp z f q hz hq hqB hf hEq
  have hsphere := minimalFixed_norm_eq_one A hA
  obtain ⟨j, U, μ, hμ, hU, hbU, hRange, hPB, hSB⟩ := hBasis A hA
  let P := finiteLinkModeProjection A hsphere U s
  let S := ContinuousLinearMap.id ℝ (LinkSobolev A s) - P
  have hData (p : Point n) (hp : p ∈ cylinder n 1) :
      lowerLinkJet A (Nat.zero_le s) ((P ∘ q) p) ∈ exceptionalLinkRange A k ∧
        is_superlinear_section A k ((S ∘ q) p) :=
    finiteLinkModeProjection_splits_high A hsphere k U μ hμ hU hbU hRange (q p)
      (is_high_link_section_smul A k (hz p hp) p.1⁻¹)
  have hQ (L : LinkSobolev A s →L[ℝ] LinkSobolev A s) :
      ContDiffOn ℝ 2 (L ∘ q) (cylinder n 1) := L.contDiff.comp_contDiffOn hq
  have hQsup (L : LinkSobolev A s →L[ℝ] LinkSobolev A s) (hL : ‖L‖ ≤ (B : ℝ)) :
      cylSup 1 (L ∘ q) < ⊤ :=
    (cylSup_comp_clm_le L hL 1 q).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hqB)
  have hF (L : LinkSobolev A s →L[ℝ] LinkSobolev A s) (hL : ‖L‖ ≤ (B : ℝ)) :
      cylHolder α 1 (L ∘ f) < ⊤ :=
    (cylHolder_comp_clm_le L hL α 1 f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
  have hPDE (p : Point n) (hp : p ∈ cylinder n 1) :
      has_shifted_jacobi_value A k hs₂ ((P ∘ q) p)
        (normalizedSuperlinearBase k (P ∘ q) p - (P ∘ f) p) ∧
      ∃ u : LinkSobolev A (s + 2),
        agrees_at_lower_order A (show s ≤ s + 2 by omega) u ((S ∘ q) p) ∧
        has_shifted_jacobi_image A k s u
          (normalizedSuperlinearBase k (S ∘ q) p - (S ∘ f) p) := by
    obtain ⟨u, hu, hJ⟩ := hEq p hp
    exact minimalFixed_projected_graph A hsphere k U μ hU hs₂ hq hp hu hJ
  have hSuper := hplus A hA αsp hsp
  change superlinearEstimateAtExponent (l + 1) n α Cplus _ _ _ _ _ _ at hSuper
  rw [minimalLinkIndicialRoot l m A hsp] at hSuper
  obtain ⟨Qp, Gp, hQp, hGp, hEp, _⟩ :=
    hSuper hαsp (S ∘ q) (S ∘ f) (fun p hp => (hData p hp).2)
      (hQ S) (hQsup S hSB) (hF S hSB) (fun p hp => (hPDE p hp).2)
  let qE : Point n → LinkSobolev A s := P ∘ q
  let fE : Point n → LinkSobolev A s := P ∘ f
  have hMinus : minimalFixedExceptionalCylinderEstimate A k n s hs₂ α Cminus :=
    hminus (show LinkAtlas (k - 1) Γ from A) hA
  have hExceptional := hMinus qE fE
  obtain ⟨Qe, Ge, hQe, hGe, hEe⟩ :=
    hExceptional (fun p hp => (hData p hp).1) (hQ P) (hQsup P hPB)
      (fun p hp => (hPDE p hp).1) (hF P hPB)
  have hZ : EqOn (fun p => p.1 • q p) z (cylinder n 1) := by
    intro p hp
    change p.1 • p.1⁻¹ • z p = z p
    rw [smul_smul, mul_inv_cancel₀ (show p.1 ≠ 0 from (show 0 < p.1 from hp.1.1).ne'), one_smul]
  exact add_minimal_fixed_high_estimates A α q f z P B Cplus Cminus hPB hq hZ
    Qp Qe Gp Ge hSB hQp hQe hGp hGe hEp hEe

end

end Schauder
