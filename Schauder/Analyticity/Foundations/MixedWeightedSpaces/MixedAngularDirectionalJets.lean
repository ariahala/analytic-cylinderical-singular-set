import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedBaseJets
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionEndpoints

/-! # Angular derivatives of the directional base jets of a joint field -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped ContDiff Topology BigOperators

noncomputable section

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The base derivative evaluated on a tuple of directions, as an angular field. -/
def mixedAngularJet (F : E × X → Y) {j : ℕ} (e : E) (w : Fin j → E) (p : X) : Y :=
  iteratedFDeriv ℝ j (fun z ↦ F (z,p)) e w

/-- Joint directions for a base jet of order `j` differentiated `k` times in angle.
The angular directions occupy the first slots. -/
def mixedJetDirections {j : ℕ} (w : Fin j → E) :
    (k : ℕ) → (Fin k → X) → Fin (j + k) → E × X
  | 0, _ => fun i ↦ (w i, 0)
  | k+1, u => Fin.cons (0, u 0) (mixedJetDirections w k (Fin.tail u))

private theorem mixedAngularJet_eq_joint {F : E × X → Y} {e : E} {p : X} {j : ℕ}
    (w : Fin j → E) (hf : ContDiffAt ℝ j F (e,p)) :
    mixedAngularJet F e w p = iteratedFDeriv ℝ j F (e,p) (fun i ↦ (w i,0)) := by
  let L := ContinuousLinearMap.inl ℝ E X
  let shift := fun v : E × X ↦ ((0 : E),p) + v
  have hs : ContDiff ℝ ∞ shift := contDiff_const.add contDiff_id
  have hp : shift (L e) = (e,p) := by simp [shift,L]
  have h := iteratedFDeriv_comp_linear_at L (F ∘ shift) e j
    ((hp.symm ▸ hf).comp (L e) (hs.contDiffAt.of_le (by simp)))
  have heq : (fun z ↦ F (z,p)) = (F ∘ shift) ∘ L := by funext z; simp [shift,L]
  rw [mixedAngularJet, heq, h]
  change iteratedFDeriv ℝ j (fun v ↦ F ((0,p) + v)) (L e) _ = _
  rw [iteratedFDeriv_comp_add_left, show (0,p) + L e = (e,p) from hp]
  rfl

private theorem smooth_mixedAngularJet_of_order {F : E × X → Y} {e : E} {p : X}
    {j : ℕ} {m N : ℕ∞ω} (w : Fin j → E) (hf : ContDiffAt ℝ N F (e,p))
    (hm : m + j ≤ N) : ContDiffAt ℝ m (mixedAngularJet F e w) p := by
  let v := fun i ↦ (w i, (0 : X))
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j ↦ E × X) Y v
  have heq : mixedAngularJet F e w =ᶠ[𝓝 p] fun q ↦ L (iteratedFDeriv ℝ j F (e,q)) := by
    have hslice : ContinuousAt (fun q : X ↦ (e,q)) p := continuousAt_const.prodMk continuousAt_id
    have hj : (j : ℕ∞ω) ≤ N := (le_add_self ..).trans hm
    filter_upwards [hslice.tendsto.eventually ((hf.of_le hj).eventually (by simp))] with q hq
    exact mixedAngularJet_eq_joint w hq
  exact ((L.contDiff.contDiffAt.comp _ (hf.iteratedFDeriv_right hm)).comp p
    (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq heq

/-- Smoothness in angle holds for every tuple of base directions. -/
theorem mixedAngularJet_smooth {F : E × X → Y} {e : E} {p : X} {j : ℕ}
    (w : Fin j → E) (hf : ContDiffAt ℝ ∞ F (e,p)) :
    ContDiffAt ℝ ∞ (mixedAngularJet F e w) p :=
  smooth_mixedAngularJet_of_order w hf (by simp)

/-- The angular derivative of a directional base jet is the joint derivative
contracted with the two tuples of coordinate directions. -/
theorem iteratedFDeriv_mixedAngularJet_apply {F : E × X → Y} {e : E} {p : X} {j : ℕ}
    (w : Fin j → E) (k : ℕ) (u : Fin k → X) (hf : ContDiffAt ℝ (j+k : ℕ) F (e,p)) :
    iteratedFDeriv ℝ k (mixedAngularJet F e w) p u =
      iteratedFDeriv ℝ (j+k) F (e,p) (mixedJetDirections w k u) := by
  induction k generalizing p with
  | zero => exact mixedAngularJet_eq_joint w hf
  | succ k ih =>
    let m := mixedJetDirections w k (Fin.tail u)
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k (mixedAngularJet F e w)) p :=
      (smooth_mixedAngularJet_of_order (m := (k+1 : ℕ)) w hf
        (by exact_mod_cast (show k+1+j ≤ j+(k+1) by omega))).differentiableAt_iteratedFDeriv
          (Nat.cast_lt.mpr (Nat.lt_succ_self k))
    have hJ : DifferentiableAt ℝ (iteratedFDeriv ℝ (j+k) F) (e,p) :=
      hf.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (by omega))
    have he : (fun q ↦ iteratedFDeriv ℝ k (mixedAngularJet F e w) q (Fin.tail u)) =ᶠ[𝓝 p]
        fun q ↦ iteratedFDeriv ℝ (j+k) F (e,q) m := by
      have hslice : ContinuousAt (fun q : X ↦ (e,q)) p := continuousAt_const.prodMk continuousAt_id
      filter_upwards [hslice.tendsto.eventually (hf.eventually (ENat.natCast_ne_coe_top _))] with q hq
      exact ih (Fin.tail u) (hq.of_le (Nat.cast_le.mpr (by omega)))
    have hcomp := (hJ.hasFDerivAt.continuousMultilinear_apply_const m).comp p
      (hasFDerivAt_prodMk_right e p)
    change HasFDerivAt (fun q ↦ iteratedFDeriv ℝ (j+k) F (e,q) m) _ p at hcomp
    rw [hdiff.iteratedFDeriv_succ_apply_left', he.fderiv_eq, hcomp.fderiv]
    rfl

omit [NormedSpace ℝ E] [NormedSpace ℝ X] in
private theorem prod_norm_mixedJetDirections {j : ℕ} (w : Fin j → E) (k : ℕ) (u : Fin k → X) :
    ∏ i, ‖mixedJetDirections w k u i‖ = (∏ i, ‖w i‖) * ∏ i, ‖u i‖ := by
  induction k with
  | zero => simp [mixedJetDirections, Prod.norm_def]
  | succ k ih =>
    let d : Fin ((j+k)+1) → E × X := mixedJetDirections w (k+1) u
    change (∏ i : Fin ((j+k)+1), ‖d i‖) = _
    calc
      _ = ‖d 0‖ * ∏ i : Fin (j+k), ‖d i.succ‖ := Fin.prod_univ_succ (n := j+k) (fun i ↦ ‖d i‖)
      _ = ‖u 0‖ * ∏ i, ‖mixedJetDirections w k (Fin.tail u) i‖ := by
        change ‖((0 : E), u 0)‖ * (∏ i, ‖mixedJetDirections w k (Fin.tail u) i‖) = _
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
      _ = _ := by rw [ih, Fin.prod_univ_succ (fun i ↦ ‖u i‖)]; dsimp only [Fin.tail]; ring

private theorem mixedJetContraction_norm_le {j k : ℕ}
    (J : (E × X) [×(j+k)]→L[ℝ] Y) (w : Fin j → E) (hw : ∀ i, ‖w i‖ ≤ 1)
    (u : Fin k → X) :
    ‖J (mixedJetDirections w k u)‖ ≤ ‖J‖ * ∏ i, ‖u i‖ := by
  apply (J.le_opNorm _).trans
  rw [prod_norm_mixedJetDirections]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))
      (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) (fun i _ ↦ hw i))) (norm_nonneg _)

/-- The operator norm of each angular jet is bounded by the corresponding joint jet. -/
theorem norm_mixedAngularJet_le {F : E × X → Y} {e : E} {p : X} {j : ℕ}
    (w : Fin j → E) (hw : ∀ i, ‖w i‖ ≤ 1) (k : ℕ) (hf : ContDiffAt ℝ ∞ F (e,p)) :
    ‖iteratedFDeriv ℝ k (mixedAngularJet F e w) p‖ ≤ ‖iteratedFDeriv ℝ (j+k) F (e,p)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro u
  rw [iteratedFDeriv_mixedAngularJet_apply w k u (hf.of_le (by simp))]
  exact mixedJetContraction_norm_le _ w hw u

/-- A bound on the joint jet one order higher controls changes of angular jets
along a convex set of base points, with both angular position and directions fixed. -/
theorem norm_mixedAngularJet_sub_le {F : E × X → Y} {S : Set E} (hS : Convex ℝ S)
    {p : X} {j : ℕ} (w : Fin j → E) (hw : ∀ i, ‖w i‖ ≤ 1) (k : ℕ) {M : ℝ}
    (hf : ∀ z ∈ S, ContDiffAt ℝ ∞ F (z,p))
    (hM : ∀ z ∈ S, ‖iteratedFDeriv ℝ (j+k+1) F (z,p)‖ ≤ M)
    {e e' : E} (he : e ∈ S) (he' : e' ∈ S) :
    ‖iteratedFDeriv ℝ k (mixedAngularJet F e w) p -
      iteratedFDeriv ℝ k (mixedAngularJet F e' w) p‖ ≤ M * dist e e' := by
  let J := iteratedFDeriv ℝ (j+k) F
  have hd (z : E) (hz : z ∈ S) : HasFDerivAt (fun y ↦ J (y,p))
      ((fderiv ℝ J (z,p)).comp (ContinuousLinearMap.inl ℝ E X)) z :=
    ((hf z hz).differentiableAt_iteratedFDeriv (ENat.natCast_lt_of_coe_top_le_withTop le_rfl _)).hasFDerivAt.comp z
      (hasFDerivAt_prodMk_left z p)
  have hD (z : E) (hz : z ∈ S) : ‖fderiv ℝ (fun y ↦ J (y,p)) z‖ ≤ M := by
    rw [(hd z hz).fderiv]
    apply (ContinuousLinearMap.opNorm_comp_le ..).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inl_le_one ℝ E X)).trans
    change ‖fderiv ℝ (iteratedFDeriv ℝ (j+k) F) (z,p)‖ ≤ M
    rw [norm_fderiv_iteratedFDeriv]
    exact hM z hz
  have hdiff : ‖J (e,p) - J (e',p)‖ ≤ M * dist e e' := by
    rw [dist_eq_norm]
    exact hS.norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦ (hd z hz).differentiableAt)
      hD he' he
  refine le_trans (b := ‖J (e,p) - J (e',p)‖) ?_ hdiff
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro u
  rw [sub_apply,
    iteratedFDeriv_mixedAngularJet_apply w k u ((hf e he).of_le (by simp)),
    iteratedFDeriv_mixedAngularJet_apply w k u ((hf e' he').of_le (by simp))]
  exact mixedJetContraction_norm_le (J (e,p) - J (e',p)) w hw u


open private exists_ball_holder_of_smooth_weight from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedBaseJets

local notation "𝔹(" n ")" => ball ((1,0) : Point n) (1/8)

/-- On the fixed normalized ball, multiplying the directional base jet by its radial
weight preserves the amplitude in the angular jet norm and in its base increments.
The same constants work at every angular point and for every joint field. -/
theorem exists_weighted_mixedAngularJet_bounds (n : ℕ) (K : ℕ → ℝ) (hK : ∀ m, 0 ≤ K m) :
    ∃ C : ℕ → ℕ → ℝ, (∀ j k, 0 ≤ C j k) ∧
      ∀ {F : Point n × X → Y} {a : ℝ} {p : X}, 0 ≤ a →
        (∀ z ∈ unitAnnulusNormalizedBase n, ContDiffAt ℝ ∞ F (z,p)) →
        (∀ z ∈ unitAnnulusNormalizedBase n, ∀ m, ‖iteratedFDeriv ℝ m F (z,p)‖ ≤ K m * a) →
        ∀ j (w : Fin j → Point n), (∀ i, ‖w i‖ ≤ 1) → ∀ k,
          let W (e : Point n) := fun q ↦ e.1 ^ j • mixedAngularJet F e w q
          (∀ e ∈ 𝔹(n), ‖iteratedFDeriv ℝ k (W e) p‖ ≤ C j k * a) ∧
            ∀ e ∈ 𝔹(n), ∀ e' ∈ 𝔹(n), ‖iteratedFDeriv ℝ k (W e) p -
              iteratedFDeriv ℝ k (W e') p‖ ≤ C j k * a * dist e e' := by
  let weight (j : ℕ) (e : Point n) := e.1 ^ j
  choose M hM hm using fun j : ℕ ↦ exists_ball_holder_of_smooth_weight (n := n) 0
    (w := weight j) (contDiff_fst.pow j).contDiffOn
  refine ⟨fun j k ↦ M j * (K (j+k) + K (j+k+1)),
    fun j k ↦ mul_nonneg (hM j) (add_nonneg (hK _) (hK _)), ?_⟩
  intro F a p ha hf hbound j w hw k W
  have hsub := ball_subset_closedBall.trans (closedBall_subset_unitAnnulusNormalizedBase n)
  have hweight := hm j (α := 1) zero_le_one le_rfl
  have hval (e : Point n) (he : e ∈ 𝔹(n)) : ‖weight j e‖ ≤ M j := by
    simpa only [norm_iteratedFDeriv_zero] using hweight.1 0 le_rfl e he
  have hinc (e e' : Point n) (he : e ∈ 𝔹(n)) (he' : e' ∈ 𝔹(n)) :
      ‖weight j e - weight j e'‖ ≤ M j * dist e e' := by
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub,
      LinearIsometryEquiv.norm_map, Real.rpow_one] using hweight.2 e he e' he'
  let J (z : Point n) := iteratedFDeriv ℝ k (mixedAngularJet F z w) p
  have hJ (e : Point n) (he : e ∈ 𝔹(n)) : ‖J e‖ ≤ K (j+k) * a :=
    (norm_mixedAngularJet_le w hw k (hf e (hsub he))).trans (hbound e (hsub he) _)
  have hW (e : Point n) (he : e ∈ 𝔹(n)) :
      iteratedFDeriv ℝ k (W e) p = weight j e • J e :=
    iteratedFDeriv_const_smul_apply' ((mixedAngularJet_smooth w (hf e (hsub he))).of_le (by simp))
  constructor
  · intro e he
    rw [hW e he, norm_smul]
    calc
      _ ≤ M j * (K (j+k) * a) := mul_le_mul (hval e he) (hJ e he) (norm_nonneg _) (hM _)
      _ ≤ M j * (K (j+k) + K (j+k+1)) * a := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hK _)) (hM _)) ha
  · intro e he e' he'
    have hsubJ : ‖J e - J e'‖ ≤ K (j+k+1) * a * dist e e' :=
      norm_mixedAngularJet_sub_le (convex_ball _ _) w hw k
        (fun z hz ↦ hf z (hsub hz)) (fun z hz ↦ hbound z (hsub hz) _) he he'
    rw [hW e he, hW e' he', show weight j e • J e - weight j e' • J e' =
        (weight j e - weight j e') • J e + weight j e' • (J e - J e') by
      rw [sub_smul, smul_sub]; abel]
    apply (norm_add_le ..).trans
    rw [norm_smul, norm_smul]
    apply (add_le_add
      (mul_le_mul (hinc e e' he he') (hJ e he) (norm_nonneg _)
        (mul_nonneg (hM _) dist_nonneg))
      (mul_le_mul (hval e' he') hsubJ (norm_nonneg _) (hM _))).trans_eq
    ring

end

end Schauder.Analyticity
