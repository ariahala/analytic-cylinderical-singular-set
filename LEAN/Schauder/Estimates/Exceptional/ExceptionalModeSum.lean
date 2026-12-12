import Schauder.Estimates.Exceptional.ExceptionalModeEquation
import Schauder.Estimates.Exceptional.ExceptionalModeSumBounds
import Schauder.Estimates.Exceptional.ExceptionalScalarEstimate
import Schauder.Geometry.Link.Spectral.LinkExceptionalSubspace

/-! Sum the scalar exceptional estimates in the three angular Sobolev orders. -/

namespace Schauder

open Filter Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

noncomputable section

open private rCylGradient_comp_clm rSqCylHessian_comp_clm
  rCylGradient_component rSqCylHessian_component
  from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem cylSup_comp_contraction_le {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (hL : ‖L‖ ≤ 1) (R : ℝ) (u : Point n → E) :
    cylSup R (L ∘ u) ≤ cylSup R u := by
  unfold cylSup
  refine iSup_le fun p => le_iSup_of_le p ?_
  exact ENNReal.ofReal_le_ofReal ((L.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) hL))

private theorem cylHolder_eq_of_eqOn {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) {u v : Point n → E} (h : EqOn u v (cylinder n R)) :
    cylHolder α R u = cylHolder α R v := by
  have he (p : cylinder n R) : u p.val = v p.val := h p.property
  simp only [cylHolder, cylSup, he]

/-- The common constant for the finite sum. Intrinsic norms of the smooth
basis vectors make this constant invariant under recharting. -/
def exceptionalModeSumConstant (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {I : Type*} [Fintype I]
    (U : I → SmoothNormalSection A) (s : ℕ) (C : I → ℝ≥0) : ℝ≥0 :=
  ∑ i, (‖smoothLinkSobolev A hsphere (s + 2) (U i)‖₊ +
      ‖smoothLinkSobolev A hsphere (s + 1) (U i)‖₊ +
      ‖smoothLinkSobolev A hsphere s (U i)‖₊) * C i

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A finite orthonormal basis of the exceptional range suffices to sum the
scalar estimates. The final two angular lifts are the same coefficient
sums as the original section and its weighted gradient. -/
theorem exceptional_estimate_of_basis (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {I : Type*} [Fintype I]
    (U : I → SmoothNormalSection A) {k n s : ℕ} (hk : 0 < k) (hs₂ : 2 ≤ s)
    (μ : I → ℝ) (hμ : ∀ i, μ i < (k : ℝ) - 1)
    (hEig : ∀ i, satisfies_link_eigen_equation A (μ i) (U i))
    (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (C : I → ℝ≥0)
    (hScalar : ∀ i, ∀ {u g : Point n → ℝ},
      ContDiffOn ℝ 2 u (cylinder n 1) → cylSup 1 u < ⊤ →
      (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k u p + ((k : ℝ) - 1 - μ i) * u p = g p) →
      cylHolder α 1 g < ⊤ →
      (cylHolder α (1 / 2) u + cylHolder α (1 / 2) (rCylGradient u) +
        cylHolder α (1 / 2) (rSqCylHessian u) ≤
          (C i : ℝ≥0∞) * (cylHolder α 1 g + cylSup 1 (fun p => p.1 • u p))) ∧
      (∀ y ∈ Metric.ball (0 : Vec n) (1 / 2),
        has_spine_value (1 / 2) (rCylGradient u) y 0) ∧
      (∀ y ∈ Metric.ball (0 : Vec n) (1 / 2),
        has_spine_value (1 / 2) (rSqCylHessian u) y 0))
    (hb : Orthonormal ℝ (fun i => (smoothLinkSobolev A hsphere 0 (U i)).val))
    (hspan : Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) =
      exceptionalLinkSubspace A k)
    (q f : Point n → LinkSobolev A s)
    (hmem : ∀ p ∈ cylinder n 1, lowerLinkJet A (Nat.zero_le s) (q p) ∈ exceptionalLinkRange A k)
    (hq : ContDiffOn ℝ 2 q (cylinder n 1)) (hqBound : cylSup 1 q < ⊤)
    (hEq : ∀ p ∈ cylinder n 1, has_shifted_jacobi_value A k hs₂ (q p)
      (p.1 • translationOp k (fun x => x.1 • q x) p - ((k : ℝ) - 1) • q p - f p))
    (hf : cylHolder α 1 f < ⊤) :
    let R : ℝ := 1 / 2
    let B : Set (Vec n) := Metric.ball 0 R
    ∃ (Q : Point n → LinkSobolev A (s + 2))
      (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1))),
      (∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (q p)) ∧
      (∀ p ∈ cylinder n R, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
        (G p) (rCylGradient q p)) ∧
      (cylHolder α R Q + cylHolder α R G + cylHolder α R (rSqCylHessian q) ≤
        (exceptionalModeSumConstant A hsphere U s C : ℝ≥0∞) *
          (cylHolder α 1 f + cylSup 1 (fun p => p.1 • q p))) ∧
      (∀ (ν : ℝ) (v : LinkJetL2 A 0), v ∈ linkEigenJets A ν →
        v ∈ exceptionalLinkRange A k → v ≠ 0 → ∀ y ∈ B, ∃ g : ℝ,
          has_spine_value 1 (fun p => linkModeCoeff A (f p) v) y g ∧
          has_spine_value R (fun p => linkModeCoeff A (q p) v) y (g / ((k : ℝ) - 1 - ν))) ∧
      (∀ y ∈ B, has_spine_value R G y 0) ∧
      (∀ y ∈ B, has_spine_value R (rSqCylHessian q) y 0) := by
  classical
  dsimp only
  let R : ℝ := 1 / 2
  let b (i : I) := (smoothLinkSobolev A hsphere 0 (U i)).val
  let w (t : ℕ) (i : I) := smoothLinkSobolev A hsphere t (U i)
  let L (v : LinkJetL2 A 0) := linkModeCoeffCLM A s v
  let M (t : ℕ) (i : I) := scalarToModeCLM (w t i)
  let a (i : I) := L (b i) ∘ q
  let J := Fin (n + 1)
  letI : NormedSpace ℝ (PiLp 2 (fun _ : J => LinkSobolev A (s + 1))) :=
    PiLp.normedSpace 2 ℝ (fun _ : J => LinkSobolev A (s + 1))
  letI : NormedSpace ℝ (PiLp 2 (fun _ : J => LinkSobolev A s)) :=
    PiLp.normedSpace 2 ℝ (fun _ : J => LinkSobolev A s)
  letI : NormedSpace ℝ (PiLp 2 (fun _ : J => PiLp 2 (fun _ : J => LinkSobolev A s))) :=
    PiLp.normedSpace 2 ℝ (fun _ : J => PiLp 2 (fun _ : J => LinkSobolev A s))
  let Qᵢ (i : I) := M (s + 2) i ∘ a i
  let Gᵢ (i : I) := mapCoordinateArrayCLM J (M (s + 1) i) ∘ rCylGradient (a i)
  let Hᵢ (i : I) := mapCoordinateMatrixCLM J (M s i) ∘ rSqCylHessian (a i)
  let Q := ∑ i, Qᵢ i
  let G := ∑ i, Gᵢ i
  let H := ∑ i, Hᵢ i
  let anchor := cylHolder α 1 f + cylSup 1 (fun p => p.1 • q p)
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hAt (p : Point n) (hp : p ∈ cylinder n 1) : ContDiffAt ℝ 2 q p :=
    hq.contDiffAt (hopen.mem_nhds hp)
  have hsub : cylinder n R ⊆ cylinder n 1 :=
    prod_mono (Ioo_subset_Ioo le_rfl (by norm_num [R])) (Metric.ball_subset_ball (by norm_num [R]))
  have hbEig (i : I) : b i ∈ linkEigenJets A (μ i) :=
    ⟨U i, hEig i, ae_smoothLinkSobolev A hsphere (U i)⟩
  have hmem' (p : Point n) (hp : p ∈ cylinder n 1) :
      lowerLinkJet A (Nat.zero_le s) (q p) ∈ Submodule.span ℝ (range b) := by
    rw [show Submodule.span ℝ (range b) = exceptionalLinkSubspace A k from hspan]
    change lowerLinkJet A (Nat.zero_le s) (q p) ∈ (exceptionalLinkSubspace A k : Set _)
    rw [exceptionalLinkSubspace_coe]
    exact hmem p hp
  have hqRep (p : Point n) (hp : p ∈ cylinder n 1) :
      q p = ∑ i, a i p • w s i := by
    rw [eq_sum_linkModeCoeff_smul_smoothLinkSobolev A hsphere U b (fun _ => rfl) hb _ (hmem' p hp)]
    simp_rw [a, Function.comp_apply, L, linkModeCoeffCLM_apply, w]
  have hScalarEq (v : LinkJetL2 A 0) (ν : ℝ) (hv : v ∈ linkEigenJets A ν)
      (p : Point n) (hp : p ∈ cylinder n 1) :
      normalizedSuperlinearBase k (L v ∘ q) p + ((k : ℝ) - 1 - ν) * (L v ∘ q) p =
        (L v ∘ f) p := by
    simp only [L, Function.comp_def, linkModeCoeffCLM_apply]
    exact exceptional_scalar_equation_of_has_shifted_jacobi_value A hsphere U b μ
      (fun _ => rfl) hEig hbEig hb hs₂ (ne_of_gt hp.1.1) (hAt p hp) (hmem' p hp) (hEq p hp) hv
  have hqCoeff (v : LinkJetL2 A 0) : ContDiffOn ℝ 2 (L v ∘ q) (cylinder n 1) :=
    (L v).contDiff.comp_contDiffOn hq
  have hqCoeffBound (v : LinkJetL2 A 0) (hv : ‖L v‖ ≤ 1) :
      cylSup 1 (L v ∘ q) < ⊤ :=
    (cylSup_comp_contraction_le (L v) hv 1 q).trans_lt hqBound
  have hfCoeff (v : LinkJetL2 A 0) (hv : ‖L v‖ ≤ 1) :
      cylHolder α 1 (L v ∘ f) < ⊤ :=
    (cylHolder_comp_contraction_le (L v) hv α 1 f).trans_lt hf
  have hscalar (i : I) :
      (cylHolder α R (a i) + cylHolder α R (rCylGradient (a i)) +
        cylHolder α R (rSqCylHessian (a i)) ≤ (C i : ℝ≥0∞) * anchor) ∧
      (∀ y ∈ Metric.ball (0 : Vec n) R, has_spine_value R (rCylGradient (a i)) y 0) ∧
      (∀ y ∈ Metric.ball (0 : Vec n) R, has_spine_value R (rSqCylHessian (a i)) y 0) := by
    have hL : ‖L (b i)‖ ≤ 1 := (norm_linkModeCoeffCLM_le A s _).trans_eq (hb.norm_eq_one i)
    obtain ⟨hbd, hg, hh⟩ := hScalar i (hqCoeff (b i)) (hqCoeffBound (b i) hL)
      (hScalarEq (b i) (μ i) (hbEig i)) (hfCoeff (b i) hL)
    refine ⟨hbd.trans (mul_le_mul_right (add_le_add
      (cylHolder_comp_contraction_le (L (b i)) hL α 1 f) ?_) _), hg, hh⟩
    have he : (fun p => p.1 • a i p) = L (b i) ∘ (fun p => p.1 • q p) := by
      funext p
      exact ((L (b i)).map_smul p.1 (q p)).symm
    rw [he]
    exact cylSup_comp_contraction_le _ hL _ _
  let S : LinkSobolev A s →L[ℝ] LinkSobolev A s := ∑ i, (M s i).comp (L (b i))
  have hS (x : LinkSobolev A s) : S x = ∑ i, L (b i) x • w s i := by
    simp [S, M]
  have hS_q (p : Point n) (hp : p ∈ cylinder n 1) : (S ∘ q) p = q p := by
    simpa only [Function.comp_apply, hS, a] using (hqRep p hp).symm
  have hD (p : Point n) (hp : p ∈ cylinder n 1) (u : Point n) :
      dirDeriv u (S ∘ q) p = dirDeriv u q p := by
    have he : S ∘ q =ᶠ[𝓝 p] q := by
      filter_upwards [hopen.mem_nhds hp] with x hx
      exact hS_q x hx
    exact congrArg (fun D : Point n →L[ℝ] LinkSobolev A s => D u) he.fderiv_eq
  have hD₂ (p : Point n) (hp : p ∈ cylinder n 1) (u v : Point n) :
      dirDeriv u (dirDeriv v (S ∘ q)) p = dirDeriv u (dirDeriv v q) p := by
    have he : dirDeriv v (S ∘ q) =ᶠ[𝓝 p] dirDeriv v q := by
      filter_upwards [hopen.mem_nhds hp] with x hx
      exact hD x hx v
    exact congrArg (fun D : Point n →L[ℝ] LinkSobolev A s => D u) he.fderiv_eq
  have hGRepr (p : Point n) (hp : p ∈ cylinder n 1) (j : J) :
      rCylGradient q p j = ∑ i, rCylGradient (a i) p j • w s i := by
    calc
      _ = rCylGradient (S ∘ q) p j := by
        rw [rCylGradient_component, rCylGradient_component, hD p hp]
      _ = _ := by
        rw [rCylGradient_comp_clm S ((hAt p hp).differentiableAt (by norm_num)), hS]
        simp only [a, rCylGradient_comp_clm _ ((hAt p hp).differentiableAt (by norm_num))]
  have hHRepr (p : Point n) (hp : p ∈ cylinder n R) : rSqCylHessian q p = H p := by
    apply PiLp.ext
    intro j
    apply PiLp.ext
    intro j'
    calc
      rSqCylHessian q p j j' = rSqCylHessian (S ∘ q) p j j' := by
        rw [rSqCylHessian_component, rSqCylHessian_component, hD₂ p (hsub hp)]
      _ = _ := by
        rw [rSqCylHessian_comp_clm S (hAt p (hsub hp)), hS]
        simp only [H, Hᵢ, Finset.sum_apply, coordinateArray_sum_apply, Function.comp_apply,
          mapCoordinateMatrixCLM_apply, M, scalarToModeCLM_apply, a,
          rSqCylHessian_comp_clm _ (hAt p (hsub hp))]
  refine ⟨Q, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [agrees_at_lower_order_iff, hqRep p (hsub hp)]
    simp only [Q, Qᵢ, Finset.sum_apply, Function.comp_apply, M, scalarToModeCLM_apply,
      map_sum, map_smul, w, lowerLinkSobolevCLM_smoothLinkSobolev]
  · intro p hp j
    rw [agrees_at_lower_order_iff, hGRepr p (hsub hp) j]
    simp only [G, Gᵢ, Finset.sum_apply, coordinateArray_sum_apply, Function.comp_apply,
      mapCoordinateArrayCLM_apply, M, scalarToModeCLM_apply, map_sum, map_smul,
      w, lowerLinkSobolevCLM_smoothLinkSobolev]
  · rw [cylHolder_eq_of_eqOn α R hHRepr]
    have hQ := cylHolder_finset_sum_le α R Finset.univ Qᵢ
    have hG := cylHolder_finset_sum_le α R Finset.univ Gᵢ
    have hH := cylHolder_finset_sum_le α R Finset.univ Hᵢ
    refine (add_le_add (add_le_add hQ hG) hH).trans ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    unfold exceptionalModeSumConstant
    push_cast
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    let D : ℝ≥0 := ‖w (s + 2) i‖₊ + ‖w (s + 1) i‖₊ + ‖w s i‖₊
    have hd₂ : ‖w (s + 2) i‖ ≤ (D : ℝ) := by
      change _ ≤ ‖w (s + 2) i‖ + ‖w (s + 1) i‖ + ‖w s i‖
      linarith only [norm_nonneg (w (s + 1) i), norm_nonneg (w s i)]
    have hd₁ : ‖w (s + 1) i‖ ≤ (D : ℝ) := by
      change _ ≤ ‖w (s + 2) i‖ + ‖w (s + 1) i‖ + ‖w s i‖
      linarith only [norm_nonneg (w (s + 2) i), norm_nonneg (w s i)]
    have hd₀ : ‖w s i‖ ≤ (D : ℝ) := by
      change _ ≤ ‖w (s + 2) i‖ + ‖w (s + 1) i‖ + ‖w s i‖
      linarith only [norm_nonneg (w (s + 2) i), norm_nonneg (w (s + 1) i)]
    have hL₂ : ‖M (s + 2) i‖ ≤ D := (norm_scalarToModeCLM_le _).trans hd₂
    have hL₁ : ‖mapCoordinateArrayCLM J (M (s + 1) i)‖ ≤ D :=
      (norm_mapCoordinateArrayCLM_le (M (s + 1) i)).trans ((norm_scalarToModeCLM_le _).trans hd₁)
    have hL₀ : ‖mapCoordinateMatrixCLM J (M s i)‖ ≤ D :=
      (norm_mapCoordinateMatrixCLM_le (M s i)).trans ((norm_scalarToModeCLM_le _).trans hd₀)
    calc
      _ ≤ (D : ℝ≥0∞) * (cylHolder α R (a i) + cylHolder α R (rCylGradient (a i)) +
          cylHolder α R (rSqCylHessian (a i))) := by
        rw [mul_add, mul_add]
        exact add_le_add
          (add_le_add (cylHolder_comp_clm_le (M (s + 2) i) hL₂ α R (a i))
            (cylHolder_comp_clm_le (mapCoordinateArrayCLM J (M (s + 1) i)) hL₁ α R
              (rCylGradient (a i))))
          (cylHolder_comp_clm_le (mapCoordinateMatrixCLM J (M s i)) hL₀ α R
            (rSqCylHessian (a i)))
      _ ≤ (D : ℝ≥0∞) * (C i * anchor) := mul_le_mul_right (hscalar i).1 _
      _ = _ := by rw [← mul_assoc]; rfl
  · intro ν v hv hvRange hv₀ y hy
    have hvspan : v ∈ Submodule.span ℝ (range b) := by
      rw [show Submodule.span ℝ (range b) = exceptionalLinkSubspace A k from hspan]
      change v ∈ (exceptionalLinkSubspace A k : Set _)
      rwa [exceptionalLinkSubspace_coe]
    have hν : ν < (k : ℝ) - 1 := by
      by_contra! hν
      have hi (i : I) : ⟪b i, v⟫_ℝ = 0 :=
        inner_eq_zero_of_mem_linkEigenJets A hsphere ((hμ i).trans_le hν).ne (hbEig i) hv
      rw [← Fintype.range_linearCombination] at hvspan
      obtain ⟨a, ha⟩ := hvspan
      rw [Fintype.linearCombination_apply] at ha
      have ha₀ : a = fun _ => 0 := funext fun i =>
        (hb.inner_right_fintype a i).symm.trans (by rw [ha, hi])
      apply hv₀
      rw [← ha, ha₀]
      simp
    have hcoeff (u : Point n → LinkSobolev A s) :
        (fun p => linkModeCoeff A (u p) v) = L v ∘ u :=
      funext fun p => (linkModeCoeffCLM_apply A v (u p)).symm
    obtain ⟨_, hadd⟩ := exists_exceptional_scalar_estimate k n hk (sub_pos.mpr hν) hα hα₁
    have hLf : cylHolder α 1 (L v ∘ f) < ⊤ :=
      (cylHolder_comp_clm_le _ (B := ‖v‖₊) (norm_linkModeCoeffCLM_le A s v) α 1 f).trans_lt
        (ENNReal.mul_lt_top ENNReal.coe_lt_top hf)
    have hLq : cylSup 1 (L v ∘ q) < ⊤ := by
      have hfinite : (‖v‖₊ : ℝ≥0∞) * cylSup 1 q < ⊤ :=
        ENNReal.mul_lt_top ENNReal.coe_lt_top hqBound
      refine lt_of_le_of_lt ?_ hfinite
      unfold cylSup
      rw [ENNReal.mul_iSup]
      refine iSup_le fun p => le_iSup_of_le p ?_
      exact (ENNReal.ofReal_le_ofReal
        ((L v).le_of_opNorm_le (norm_linkModeCoeffCLM_le A s v) (q p))).trans_eq (by
          rw [ENNReal.ofReal_mul (norm_nonneg v),
            show ENNReal.ofReal ‖v‖ = (‖v‖₊ : ℝ≥0∞) by
              simpa only [coe_nnNorm] using (ENNReal.ofReal_coe_nnreal (p := ‖v‖₊))])
    rw [hcoeff q, hcoeff f]
    exact (hadd (hqCoeff v) hLq (hScalarEq v ν hv) hLf).2.1 y hy
  · intro y hy
    exact has_spine_value_finset_sum_zero R Finset.univ Gᵢ y fun i _ =>
      has_spine_value_comp_clm_zero (mapCoordinateArrayCLM J (M (s + 1) i))
        ((hscalar i).2.1 y hy)
  · intro y hy
    have h := has_spine_value_finset_sum_zero R Finset.univ Hᵢ y fun i _ =>
      has_spine_value_comp_clm_zero (mapCoordinateMatrixCLM J (M s i)) ((hscalar i).2.2 y hy)
    apply Filter.Tendsto.congr' ?_ h
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (hHRepr p hp).symm

end

end Schauder
