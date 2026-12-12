import Schauder.Estimates.Exceptional.ExceptionalTraceLiftJets
import Schauder.Estimates.Exceptional.ExceptionalZeroTraceEstimate
import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralEstimate
import Schauder.Estimates.Translation.TranslationJetLinearity
import Schauder.Analysis.Holder.CylinderHolderAlgebra

/-! The scalar exceptional-mode estimate with an arbitrary forcing trace. -/

namespace Schauder

open Filter Metric Set
open scoped BigOperators ENNReal NNReal Topology

open private rCylGradient_component rSqCylHessian_component
  from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

private theorem norm_piLp_two_le_card_mul {m : ℕ} {E : Type*} [NormedAddCommGroup E]
    (v : PiLp 2 (fun _ : Fin m => E)) {K : ℝ} (h : ∀ i, ‖v i‖ ≤ K) :
    ‖v‖ ≤ m * K := by
  calc
    ‖v‖ ≤ ∑ i, ‖v i‖ := norm_piLp_two_le_sum _
    _ ≤ ∑ _ : Fin m, K := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

private theorem exceptional_add_lift_bounds {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {α : ℝ≥0} (hα : 0 < α) {H U L : Point n → E} {V : Vec n → E} (hV : Continuous V)
    {a b : ℝ≥0}
    (hEq : ∀ p ∈ cylinder n (1 / 2), H p = U p + L p)
    (hU : ∀ p ∈ cylinder n (1 / 2), ‖U p‖ ≤ (a : ℝ) * p.1 ^ (α : ℝ))
    (hUi : ∀ p ∈ cylinder n (1 / 2), ∀ w ∈ cylinder n (1 / 2),
      ‖U p - U w‖ ≤ (a : ℝ) * jointDist p w ^ (α : ℝ))
    (hL : ∀ p ∈ cylinder n (1 / 2), ‖L p‖ ≤ (b : ℝ))
    (hLi : ∀ p ∈ cylinder n (1 / 2), ∀ w ∈ cylinder n (1 / 2),
      ‖L p - L w‖ ≤ (b : ℝ) * jointDist p w ^ (α : ℝ))
    (hLr : ∀ p ∈ cylinder n (1 / 2), ‖L p - V p.2‖ ≤ (b : ℝ) * p.1 ^ (α : ℝ)) :
    cylHolder α (1 / 2) H ≤ (↑((a + b) + (a + b)) : ℝ≥0∞) ∧
      ∀ y, has_spine_value (1 / 2) H y (V y) := by
  constructor
  · apply cylHolder_le_of_pointwise α (1 / 2) H (a + b) (a + b)
    · intro p hp
      have hr : p.1 ^ (α : ℝ) ≤ 1 :=
        Real.rpow_le_one hp.1.1.le (hp.1.2.trans (by norm_num)).le α.coe_nonneg
      rw [hEq p hp, NNReal.coe_add]
      exact (norm_add_le _ _).trans (add_le_add
        ((hU p hp).trans (mul_le_of_le_one_right a.coe_nonneg hr)) (hL p hp))
    · intro p hp w hw
      rw [hEq p hp, hEq w hw, add_sub_add_comm, NNReal.coe_add, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (hUi p hp w hw) (hLi p hp w hw))
  · intro y
    apply has_spine_value_of_radial_error (show (0 : ℝ) < α from hα) hV.continuousAt
      (C := (a : ℝ) + b)
    intro p hp
    rw [hEq p hp, add_sub_assoc, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hU p hp) (hLr p hp))

/-- The joint Hölder estimate and spine traces for a bounded exceptional
scalar coefficient. Its zeroth-order norm on the right is the supremum of
the original height `r * q`. -/
theorem exists_exceptional_scalar_estimate (k n : ℕ) (hk : 0 < k) {c : ℝ} (hc : 0 < c)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {q f : Point n → ℝ},
      ContDiffOn ℝ 2 q (cylinder n 1) →
      cylSup 1 q < ⊤ →
      (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k q p + c * q p = f p) →
      cylHolder α 1 f < ⊤ →
      (cylHolder α (1 / 2) q + cylHolder α (1 / 2) (rCylGradient q) +
        cylHolder α (1 / 2) (rSqCylHessian q) ≤
          (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 (fun p => p.1 • q p))) ∧
      (∀ y ∈ Metric.ball (0 : Vec n) (1 / 2), ∃ b : ℝ,
        has_spine_value 1 f y b ∧ has_spine_value (1 / 2) q y (b / c)) ∧
      (∀ y ∈ Metric.ball (0 : Vec n) (1 / 2), has_spine_value (1 / 2) (rCylGradient q) y 0) ∧
      (∀ y ∈ Metric.ball (0 : Vec n) (1 / 2), has_spine_value (1 / 2) (rSqCylHessian q) y 0) := by
  obtain ⟨A, hA, hLift⟩ := exists_exceptional_trace_lift k n hc
  obtain ⟨B, hB, hLiftJets⟩ := exists_exceptional_trace_lift_jet_bounds n hc
  obtain ⟨C₀, hZero⟩ := exists_exceptional_zero_trace_jet_bounds k n hk hc hα hα₁
  let I : ℝ≥0 := ⟨2 * c⁻¹, by positivity⟩
  let J : ℝ≥0 := ⟨B, hB⟩
  let K : ℝ≥0 := 1 + I + ⟨A, hA⟩
  let N : ℝ≥0 := (n + 1 : ℕ)
  refine ⟨2 * ((C₀ * K + I) + (N * (C₀ * K) + J) + (N * (N * (C₀ * K)) + J)), ?_⟩
  intro q f hq hbound heq hf
  let z : Point n → ℝ := fun p => p.1 • q p
  have hz : cylSup 1 z < ⊤ := by
    have hle : cylSup 1 z ≤ cylSup 1 q := by
      apply iSup_le
      intro p
      change ENNReal.ofReal ‖p.val.1 • q p.val‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg p.property.1.1.le]
      exact (ENNReal.ofReal_le_ofReal
        (mul_le_of_le_one_left (norm_nonneg _) p.property.1.2.le)).trans (le_iSup_of_le p le_rfl)
    exact hle.trans_lt hbound
  let F := (cylHolder α 1 f).toNNReal
  let Z := (cylSup 1 z).toNNReal
  let M := F + Z
  have hFM : (F : ℝ) ≤ M := le_add_of_nonneg_right Z.coe_nonneg
  have hF : (F : ℝ) = (cylHolder α 1 f).toReal := ENNReal.coe_toNNReal_eq_toReal _
  have hZ (p : Point n) (hp : p ∈ cylinder n 1) : p.1 * ‖q p‖ ≤ (Z : ℝ) := by
    rw [show (Z : ℝ) = (cylSup 1 z).toReal from ENNReal.coe_toNNReal_eq_toReal _]
    simpa only [z, norm_smul, Real.norm_of_nonneg hp.1.1.le] using norm_le_toReal_cylSup hz hp
  obtain ⟨V, hV, hVhold, hL, hLeq, hLsize, hLrate, hLinc, hGsize, hGinc⟩ := hLift hα hα₁ hf
  let S := traceMollify (standardTraceBump n) V
  let L : Point n → ℝ := fun p => c⁻¹ * S p
  let g := fun p => f p - S p - c⁻¹ * normalizedSuperlinearBase k S p
  let u := q - L
  have hU : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hsub : cylinder n (1 / 2) ⊆ cylinder n 1 :=
    Set.prod_mono (Set.Ioo_subset_Ioo le_rfl (by norm_num)) (ball_subset_ball (by norm_num))
  have hu : ContDiffOn ℝ 2 u (cylinder n 1) := hq.sub hL
  have hequ (p : Point n) (hp : p ∈ cylinder n 1) :
      normalizedSuperlinearBase k u p + c * u p = g p := by
    change normalizedSuperlinearBase k (q - L) p + c * (q p - L p) = g p
    rw [normalizedSuperlinearBase_sub k (hq.contDiffAt (hU.mem_nhds hp))
      (hL.contDiffAt (hU.mem_nhds hp)), mul_sub, ← add_sub_add_comm, heq p hp]
    rw [show normalizedSuperlinearBase k L p + c * L p = f p - g p from hLeq p hp]
    abel
  have hLnorm (p : Point n) (hp : p ∈ cylinder n 1) : ‖L p‖ ≤ (↑(I * F) : ℝ) := by
    rw [NNReal.coe_mul, hF]
    exact hLsize p hp
  have hub : ∃ U : ℝ, 0 ≤ U ∧ ∀ p ∈ cylinder n 1, ‖u p‖ ≤ U := by
    refine ⟨(cylSup 1 q).toReal + ↑(I * F), by positivity, ?_⟩
    exact fun p hp => (norm_sub_le _ _).trans
      (add_le_add (norm_le_toReal_cylSup hbound hp) (hLnorm p hp))
  have hua (p : Point n) (hp : p ∈ cylinder n 1) : p.1 * ‖u p‖ ≤ (↑(K * M) : ℝ) := by
    have hK₁ : (1 : ℝ) ≤ K := by
      change 1 ≤ 1 + (I : ℝ) + A
      linarith only [I.coe_nonneg, hA]
    have hKI : (I : ℝ) ≤ K := by
      change (I : ℝ) ≤ 1 + (I : ℝ) + A
      linarith only [hA]
    calc
      _ ≤ p.1 * (‖q p‖ + ‖L p‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp.1.1.le
      _ ≤ (Z : ℝ) + ↑(I * F) := by
        rw [mul_add]
        exact add_le_add (hZ p hp)
          ((mul_le_of_le_one_left (norm_nonneg _) hp.1.2.le).trans (hLnorm p hp))
      _ ≤ (K : ℝ) * Z + (K : ℝ) * F := add_le_add
        (le_mul_of_one_le_left Z.coe_nonneg hK₁) (mul_le_mul_of_nonneg_right hKI F.coe_nonneg)
      _ = _ := by change _ = (K : ℝ) * (F + Z); rw [mul_add, add_comm]
  have hAM : A * (F : ℝ) ≤ (↑(K * M) : ℝ) := by
    apply mul_le_mul _ hFM F.coe_nonneg K.coe_nonneg
    change A ≤ 1 + (I : ℝ) + A
    linarith only [I.coe_nonneg]
  let T := C₀ * (K * M)
  obtain ⟨⟨huv, hui⟩, hu₁, hu₂⟩ := hZero hu hub hequ hua
    (fun p hp => (hGsize p hp).trans (by
      rw [← hF]
      exact mul_le_mul_of_nonneg_right hAM (Real.rpow_nonneg hp.1.1.le _)))
    (fun p hp w hw => (hGinc p hp w hw).trans (by
      rw [← hF]
      exact mul_le_mul_of_nonneg_right hAM
        (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)))
  obtain ⟨hLjets, hLjeti⟩ := hLiftJets hα hVhold
  have hgrad (p : Point n) (hp : p ∈ cylinder n (1 / 2)) :
      rCylGradient q p = rCylGradient u p + rCylGradient L p := by
    obtain ⟨h₁, _⟩ := cylinder_jets_sub q L (hq.contDiffAt (hU.mem_nhds (hsub hp)))
      (hL.contDiffAt (hU.mem_nhds (hsub hp)))
    change p.1 • cylGradient q p = p.1 • cylGradient u p + p.1 • cylGradient L p
    rw [show cylGradient u p = _ from h₁, smul_sub, sub_add_cancel]
  have hhess (p : Point n) (hp : p ∈ cylinder n (1 / 2)) :
      rSqCylHessian q p = rSqCylHessian u p + rSqCylHessian L p := by
    obtain ⟨_, h₂⟩ := cylinder_jets_sub q L (hq.contDiffAt (hU.mem_nhds (hsub hp)))
      (hL.contDiffAt (hU.mem_nhds (hsub hp)))
    change p.1 • weightedHessian q p = p.1 • weightedHessian u p + p.1 • weightedHessian L p
    rw [show weightedHessian u p = _ from h₂, smul_sub, sub_add_cancel]
  have hGradSize (p : Point n) (hp : p ∈ cylinder n (1 / 2)) :
      ‖rCylGradient u p‖ ≤ (↑(N * T) : ℝ) * p.1 ^ (α : ℝ) := by
    rw [NNReal.coe_mul, mul_assoc]
    apply norm_piLp_two_le_card_mul
    exact fun i => by simpa only [rCylGradient_component, smul_eq_mul] using (hu₁ i).1 p hp
  have hGradInc (p : Point n) (hp : p ∈ cylinder n (1 / 2))
      (w : Point n) (hw : w ∈ cylinder n (1 / 2)) :
      ‖rCylGradient u p - rCylGradient u w‖ ≤ (↑(N * T) : ℝ) * jointDist p w ^ (α : ℝ) := by
    rw [NNReal.coe_mul, mul_assoc]
    apply norm_piLp_two_le_card_mul
    intro i
    change ‖rCylGradient u p i - rCylGradient u w i‖ ≤ _
    simpa only [rCylGradient_component, smul_eq_mul] using (hu₁ i).2 p hp w hw
  have hHessSize (p : Point n) (hp : p ∈ cylinder n (1 / 2)) :
      ‖rSqCylHessian u p‖ ≤ (↑(N * (N * T)) : ℝ) * p.1 ^ (α : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_mul, mul_assoc, mul_assoc]
    apply norm_piLp_two_le_card_mul
    intro i
    apply norm_piLp_two_le_card_mul
    exact fun j => by simpa only [rSqCylHessian_component, smul_eq_mul] using (hu₂ i j).1 p hp
  have hHessInc (p : Point n) (hp : p ∈ cylinder n (1 / 2))
      (w : Point n) (hw : w ∈ cylinder n (1 / 2)) :
      ‖rSqCylHessian u p - rSqCylHessian u w‖ ≤
        (↑(N * (N * T)) : ℝ) * jointDist p w ^ (α : ℝ) := by
    rw [NNReal.coe_mul, NNReal.coe_mul, mul_assoc, mul_assoc]
    apply norm_piLp_two_le_card_mul
    intro i
    change ‖rSqCylHessian u p i - rSqCylHessian u w i‖ ≤ _
    apply norm_piLp_two_le_card_mul
    intro j
    change ‖rSqCylHessian u p i j - rSqCylHessian u w i j‖ ≤ _
    simpa only [rSqCylHessian_component, smul_eq_mul] using (hu₂ i j).2 p hp w hw
  have hIL : c⁻¹ * (F : ℝ) ≤ (↑(I * M) : ℝ) := by
    rw [NNReal.coe_mul]
    apply mul_le_mul _ hFM F.coe_nonneg I.coe_nonneg
    change c⁻¹ ≤ 2 * c⁻¹
    linarith only [inv_nonneg.mpr hc.le]
  obtain ⟨hQ, hQtr⟩ := exceptional_add_lift_bounds hα
    ((hVhold.continuous hα).div_const c) (a := T) (b := I * M)
    (fun p _ => (sub_add_cancel (q p) (L p)).symm) huv hui
    (fun p hp => (hLnorm p (hsub hp)).trans
      (by rw [NNReal.coe_mul, NNReal.coe_mul]; exact mul_le_mul_of_nonneg_left hFM I.coe_nonneg))
    (fun p _ w _ => (hLinc p w).trans (by
      rw [← hF]
      exact mul_le_mul_of_nonneg_right hIL
        (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _)))
    (fun p hp => (hLrate p (hsub hp)).trans (by
      rw [← hF]
      exact mul_le_mul_of_nonneg_right hIL (Real.rpow_nonneg hp.1.1.le _)))
  have hJF : B * (F : ℝ) ≤ (↑(J * M) : ℝ) := mul_le_mul_of_nonneg_left hFM hB
  have hJs (p : Point n) (hp : p ∈ cylinder n (1 / 2)) :
      ‖rCylGradient L p‖ + ‖rSqCylHessian L p‖ ≤ (↑(J * M) : ℝ) * p.1 ^ (α : ℝ) :=
    (hLjets p (hsub hp)).trans (mul_le_mul_of_nonneg_right hJF (Real.rpow_nonneg hp.1.1.le _))
  have hJi (p : Point n) (hp : p ∈ cylinder n (1 / 2))
      (w : Point n) (hw : w ∈ cylinder n (1 / 2)) :
      ‖rCylGradient L p - rCylGradient L w‖ + ‖rSqCylHessian L p - rSqCylHessian L w‖ ≤
        (↑(J * M) : ℝ) * jointDist p w ^ (α : ℝ) :=
    (hLjeti p (hsub hp) w (hsub hw)).trans
      (mul_le_mul_of_nonneg_right hJF (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))
  have hJs₁ (p : Point n) (hp : p ∈ cylinder n (1 / 2)) :
      ‖rCylGradient L p‖ ≤ (↑(J * M) : ℝ) * p.1 ^ (α : ℝ) :=
    (le_add_of_nonneg_right (norm_nonneg (rSqCylHessian L p))).trans (hJs p hp)
  have hJs₂ (p : Point n) (hp : p ∈ cylinder n (1 / 2)) :
      ‖rSqCylHessian L p‖ ≤ (↑(J * M) : ℝ) * p.1 ^ (α : ℝ) :=
    (le_add_of_nonneg_left (norm_nonneg (rCylGradient L p))).trans (hJs p hp)
  have hrad (p : Point n) (hp : p ∈ cylinder n (1 / 2)) : p.1 ^ (α : ℝ) ≤ 1 :=
    Real.rpow_le_one hp.1.1.le (hsub hp).1.2.le α.coe_nonneg
  obtain ⟨hG, hGtr⟩ := exceptional_add_lift_bounds hα (continuous_const (y := 0))
    hgrad hGradSize hGradInc
    (fun p hp => (hJs₁ p hp).trans (mul_le_of_le_one_right (J * M).coe_nonneg (hrad p hp)))
    (fun p hp w hw => (le_add_of_nonneg_right (norm_nonneg _)).trans (hJi p hp w hw))
    (fun p hp => by simpa only [sub_zero] using hJs₁ p hp)
  obtain ⟨hH, hHtr⟩ := exceptional_add_lift_bounds hα (continuous_const (y := 0))
    hhess hHessSize hHessInc
    (fun p hp => (hJs₂ p hp).trans (mul_le_of_le_one_right (J * M).coe_nonneg (hrad p hp)))
    (fun p hp w hw => (le_add_of_nonneg_left (norm_nonneg _)).trans (hJi p hp w hw))
    (fun p hp => by simpa only [sub_zero] using hJs₂ p hp)
  refine ⟨?_, ?_, fun y _ => hGtr y, fun y _ => hHtr y⟩
  · refine (add_le_add (add_le_add hQ hG) hH).trans_eq ?_
    rw [← ENNReal.coe_add, ← ENNReal.coe_add]
    have hM : (M : ℝ≥0∞) = cylHolder α 1 f + cylSup 1 z := by
      rw [show M = F + Z from rfl, ENNReal.coe_add, ENNReal.coe_toNNReal hf.ne,
        show (Z : ℝ≥0∞) = cylSup 1 z from ENNReal.coe_toNNReal hz.ne]
    change _ = _ * (cylHolder α 1 f + cylSup 1 z)
    rw [← hM, ← ENNReal.coe_mul]
    congr 1
    dsimp only [T]
    ring
  · intro y hy
    exact ⟨V y, hV y (ball_subset_ball (by norm_num) hy), hQtr y⟩

end Schauder
