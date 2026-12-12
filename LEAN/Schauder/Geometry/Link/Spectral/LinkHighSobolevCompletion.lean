import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Completing the superlinear angular Sobolev norm comparison

The bounded weighted coefficient map and its bounded inverse on finite
sequences determine an equivalence on the completed Sobolev space.
-/

namespace Schauder

open scoped BigOperators InnerProductSpace ENNReal
open Filter Set

noncomputable section

private def linkValueCLM {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (s : ℕ) :
    LinkSobolev A s →L[ℝ] LinkJetL2 A 0 :=
  (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))

private theorem linkValueCLM_apply {l d s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (u : LinkSobolev A s) : linkValueCLM A s u = lowerLinkJet A (Nat.zero_le s) u :=
  lowerLinkSobolevCLM_val A (Nat.zero_le s) u

/-- The completed geometric Sobolev sections whose value jets are superlinear. -/
def linkHighSobolevSubspace {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (k s : ℕ) : Submodule ℝ (LinkSobolev A s) :=
  (superlinearSubspace A k).comap (linkValueCLM A s).toLinearMap

instance instNormedSpaceLinkHighSobolevSubspace {l d k s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) :
    NormedSpace ℝ ↥(linkHighSobolevSubspace A k s) := by
  let _ : NormedSpace ℝ (LinkSobolev A s) := Submodule.normedSpace (linkSobolevSubspace A s)
  exact Submodule.normedSpace (linkHighSobolevSubspace A k s)

/-- The high Sobolev subspace imposes the existing order-zero mode condition. -/
theorem mem_linkHighSobolevSubspace_iff {l d k s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (u : LinkSobolev A s) :
    u ∈ linkHighSobolevSubspace A k s ↔ is_superlinear_section A k u := by
  change linkValueCLM A s u ∈ superlinearSubspace A k ↔ _
  rw [linkValueCLM_apply, is_superlinear_section_iff]

private theorem exists_lp_equiv_of_bounded_finset_lifts {I U : Type*}
    [DecidableEq I] [NormedAddCommGroup U] [NormedSpace ℝ U] [CompleteSpace U]
    (T : U →L[ℝ] lp (fun _ : I => ℝ) 2) (hT : Function.Injective T)
    {D : ℝ} (hD : 0 ≤ D)
    (hlift : ∀ (F : Finset I) (c : I → ℝ), ∃ u : U,
      T u = ∑ i ∈ F, lp.single 2 i (c i) ∧ ‖u‖ ≤ D * ‖∑ i ∈ F, lp.single 2 i (c i)‖) :
    ∃ e : U ≃L[ℝ] lp (fun _ : I => ℝ) 2,
      e.toContinuousLinearMap = T ∧ ‖e.symm.toContinuousLinearMap‖ ≤ D := by
  classical
  let f : (I →₀ ℝ) →ₗ[ℝ] lp (fun _ : I => ℝ) 2 :=
    Finsupp.lsum ℝ (fun i => lp.lsingle (𝕜 := ℝ) (E := fun _ : I => ℝ) 2 i)
  have hf (c : I →₀ ℝ) : f c = ∑ i ∈ c.support, lp.single 2 i (c i) :=
    Finsupp.lsum_apply ℝ (fun i => lp.lsingle (𝕜 := ℝ) (E := fun _ : I => ℝ) 2 i) c
  have hdense : DenseRange f := by
    intro x
    have hsum := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num) x
    apply mem_closure_of_tendsto hsum
    refine Eventually.of_forall fun F => ⟨∑ i ∈ F, Finsupp.single i (x i), ?_⟩
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => Finsupp.lsum_single ℝ _ _ _)
  have hf_range (c : I →₀ ℝ) : f c ∈ LinearMap.range T.toLinearMap := by
    obtain ⟨u, hu, _⟩ := hlift c.support c
    exact ⟨u, hu.trans (hf c).symm⟩
  let Ti := LinearEquiv.ofInjective T.toLinearMap hT
  let g : (I →₀ ℝ) →ₗ[ℝ] U := Ti.symm.toLinearMap.comp (f.codRestrict _ hf_range)
  have hTg (c : I →₀ ℝ) : T (g c) = f c :=
    LinearEquiv.ofInjective_symm_apply T.toLinearMap (h := hT) ⟨f c, hf_range c⟩
  have hbound (c : I →₀ ℝ) : ‖g c‖ ≤ D * ‖f c‖ := by
    obtain ⟨u, hu, hnorm⟩ := hlift c.support c
    have heq := hT ((hTg c).trans ((hf c).trans hu.symm))
    rw [heq, hf]
    exact hnorm
  let G := g.extendOfNorm f
  have hG (c : I →₀ ℝ) : G (f c) = g c :=
    LinearMap.extendOfNorm_eq hdense ⟨D, hbound⟩ c
  have hright (x : lp (fun _ : I => ℝ) 2) : T (G x) = x := by
    refine hdense.induction_on x (isClosed_eq (T.continuous.comp G.continuous) continuous_id) ?_
    intro c
    rw [hG, hTg]
  let e : U ≃L[ℝ] lp (fun _ : I => ℝ) 2 :=
    { T.toLinearMap with
      invFun := G
      left_inv := fun u => hT (hright (T u))
      right_inv := hright
      continuous_toFun := T.continuous
      continuous_invFun := G.continuous }
  exact ⟨e, rfl, LinearMap.opNorm_extendOfNorm_le hdense hD hbound⟩

set_option maxHeartbeats 900000 in
/-- Two finite-sequence bounds identify the completed high geometric Sobolev
space with the corresponding weighted coefficient space. -/
theorem exists_linkHighSobolev_coeff_equiv {l d k s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {I : Type*}
    (b : HilbertBasis I ℝ ↥(superlinearSubspace A k))
    (w : I → ℝ) (hw : ∀ i, 0 < w i) {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcoeff : ∀ (u : ↥(linkHighSobolevSubspace A k s)) (F : Finset I),
      ∑ i ∈ F, (w i * ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ) ^ 2 ≤
        (C * ‖u‖) ^ 2)
    (hlift : ∀ (F : Finset I) (c : I → ℝ), ∃ u : LinkSobolev A s,
      lowerLinkJet A (Nat.zero_le s) u = ∑ i ∈ F, (c i / w i) • (b i).val ∧
        ‖u‖ ≤ D * Real.sqrt (∑ i ∈ F, (c i) ^ 2)) :
    ∃ e : ↥(linkHighSobolevSubspace A k s) ≃L[ℝ] lp (fun _ : I => ℝ) 2,
      (∀ u i, e u i = w i * ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ) ∧
      ‖e.toContinuousLinearMap‖ ≤ C ∧ ‖e.symm.toContinuousLinearMap‖ ≤ D := by
  classical
  let S := linkHighSobolevSubspace A k s
  let V : S →L[ℝ] superlinearSubspace A k :=
    ((linkValueCLM A s).comp S.subtypeL).codRestrict _ fun u => u.property
  have hV (u : S) : (V u).val = lowerLinkJet A (Nat.zero_le s) u.val :=
    linkValueCLM_apply A u.val
  let coef (u : S) (i : I) : ℝ := w i * b.repr (V u) i
  have hform (u : S) (i : I) :
      coef u i = w i * ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ := by
    change w i * b.repr (V u) i = _
    rw [b.repr_apply_apply, ← hV]
    rfl
  have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hbnd (u : S) (F : Finset I) :
      ∑ i ∈ F, ‖coef u i‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖u‖) ^ (2 : ℝ≥0∞).toReal := by
    simpa only [hform, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      using hcoeff u F
  let Tb : S →ₗ[ℝ] lp (fun _ : I => ℝ) 2 :=
    { toFun := fun u => ⟨coef u, memℓp_gen' (hbnd u)⟩
      map_add' := fun u v => by
        apply lp.ext
        funext i
        change w i * b.repr (V (u + v)) i = w i * b.repr (V u) i + w i * b.repr (V v) i
        rw [map_add, map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun a u => by
        apply lp.ext
        funext i
        change w i * b.repr (V (a • u)) i = a * (w i * b.repr (V u) i)
        rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  have hTb (u : S) : ‖Tb u‖ ≤ C * ‖u‖ :=
    lp.norm_le_of_forall_sum_le htwo (mul_nonneg hC (norm_nonneg u)) (hbnd u)
  let T := Tb.mkContinuous C hTb
  have hTapply (u : S) (i : I) : T u i = coef u i := rfl
  have hinj : Function.Injective T := by
    intro u v huv
    apply Subtype.ext
    apply lowerLinkSobolevCLM_injective A hsphere (Nat.zero_le s)
    apply Subtype.ext
    rw [lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val, ← hV, ← hV]
    apply congrArg Subtype.val
    apply b.repr.injective
    apply lp.ext
    funext i
    apply mul_left_cancel₀ (hw i).ne'
    exact congrArg (fun a : lp (fun _ : I => ℝ) 2 => a i) huv
  have hclosed : IsClosed (S : Set (LinkSobolev A s)) := by
    change IsClosed ((linkValueCLM A s) ⁻¹' (superlinearSubspace A k : Set (LinkJetL2 A 0)))
    exact isClosed_closure.preimage (linkValueCLM A s).continuous
  let _ : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  let completeS : CompleteSpace S := hclosed.completeSpace_coe
  let normedS : NormedSpace ℝ S := instNormedSpaceLinkHighSobolevSubspace A
  have hfin (F : Finset I) (c : I → ℝ) : ∃ u : S,
      T u = ∑ i ∈ F, lp.single 2 i (c i) ∧ ‖u‖ ≤ D * ‖∑ i ∈ F, lp.single 2 i (c i)‖ := by
    obtain ⟨u, hu, hunorm⟩ := hlift F c
    have huMem : u ∈ S := by
      change linkValueCLM A s u ∈ superlinearSubspace A k
      rw [linkValueCLM_apply, hu]
      exact (superlinearSubspace A k).sum_mem fun i _ =>
        (superlinearSubspace A k).smul_mem _ (b i).property
    let v : S := ⟨u, huMem⟩
    have hVv : V v = ∑ i ∈ F, (c i / w i) • b i := by
      apply Subtype.ext
      rw [hV]
      change lowerLinkJet A (Nat.zero_le s) u =
        (superlinearSubspace A k).subtype (∑ i ∈ F, (c i / w i) • b i)
      rw [map_sum, hu]
      exact Finset.sum_congr rfl fun _ _ => rfl
    refine ⟨v, ?_, ?_⟩
    · apply lp.ext
      funext i
      change w i * b.repr (V v) i = (∑ j ∈ F, lp.single 2 j (c j)) i
      rw [hVv, map_sum, lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum,
        lp.coeFn_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, b.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h : i = j
      · subst j
        rw [lp.single_apply_self, lp.single_apply_self, mul_one, mul_div_cancel₀ _ (hw i).ne']
      · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]
    · have hsq : ‖∑ i ∈ F, lp.single 2 i (c i)‖ ^ 2 = ∑ i ∈ F, (c i) ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
          using lp.norm_sum_single htwo c F
      rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] at hunorm
      exact hunorm
  obtain ⟨e, he, heinv⟩ := @exists_lp_equiv_of_bounded_finset_lifts I ↥S
    (Classical.decEq I) inferInstance normedS completeS T hinj D hD hfin
  refine ⟨e, ?_, ?_, heinv⟩
  · intro u i
    change e.toContinuousLinearMap u i = _
    rw [he, hTapply, hform]
  · rw [he]
    exact @LinearMap.mkContinuous_norm_le ℝ ℝ ↥S ↥(lp (fun _ : I => ℝ) 2)
      inferInstance inferInstance inferInstance inferInstance normedS inferInstance _ Tb C hC hTb

/-- The continuous coefficient equivalence gives a two-sided comparison
with the square root of the weighted square sum. -/
theorem linkHighSobolev_weighted_coeff_norm_bounds {l d k s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) {I : Type*} (b : HilbertBasis I ℝ ↥(superlinearSubspace A k))
    (w : I → ℝ) (e : ↥(linkHighSobolevSubspace A k s) ≃L[ℝ] lp (fun _ : I => ℝ) 2)
    (hcoef : ∀ u i, e u i = w i * ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ)
    {C D : ℝ} (hC : ‖e.toContinuousLinearMap‖ ≤ C) (hD : ‖e.symm.toContinuousLinearMap‖ ≤ D)
    (u : ↥(linkHighSobolevSubspace A k s)) :
    let a i := w i * ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ
    Summable (fun i => (a i) ^ 2) ∧ Real.sqrt (∑' i, (a i) ^ 2) ≤ C * ‖u‖ ∧
      ‖u‖ ≤ D * Real.sqrt (∑' i, (a i) ^ 2) := by
  dsimp only
  have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  refine ⟨?_, ?_⟩
  · simpa only [hcoef, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      using (lp.memℓp (e u)).summable htwo
  have hsq : ‖e u‖ ^ 2 =
      ∑' i, (w i * ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ) ^ 2 := by
    simpa only [hcoef, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      using lp.norm_rpow_eq_tsum htwo (e u)
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
  let normedS : NormedSpace ℝ ↥(linkHighSobolevSubspace A k s) :=
    instNormedSpaceLinkHighSobolevSubspace A
  constructor
  · have h := @ContinuousLinearMap.le_opNorm ℝ ℝ
      ↥(linkHighSobolevSubspace A k s) ↥(lp (fun _ : I => ℝ) 2)
      inferInstance inferInstance inferInstance inferInstance normedS inferInstance
      (RingHom.id ℝ) inferInstance e.toContinuousLinearMap u
    exact h.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  · have h := @ContinuousLinearMap.le_opNorm ℝ ℝ
      ↥(lp (fun _ : I => ℝ) 2) ↥(linkHighSobolevSubspace A k s)
      inferInstance inferInstance inferInstance inferInstance inferInstance normedS
      (RingHom.id ℝ) inferInstance e.symm.toContinuousLinearMap (e u)
    change ‖e.symm (e u)‖ ≤ _ at h
    rw [e.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

end

end Schauder
