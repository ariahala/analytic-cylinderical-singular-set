import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneFlat
import Schauder.Estimates.DegreeOne.Flux.DegreeOneTensorFluxFlat
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneInteriorGradient
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneInteriorHessian
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneWeightedRay
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneTargetTransport

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

private theorem degree_one_forcing_decay {n d : ℕ} {α : ℝ≥0} {f : Point n → Vec d}
    (hf : cylHolder α 1 f < ⊤)
    (ht : ∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y 0)
    (p : Point n) (hp : p ∈ cylinder n 1) :
    ‖f p‖ ≤ (cylHolder α 1 f).toReal * p.1 ^ (α : ℝ) := by
  let l := 𝓝[cylinder n 1] (0, p.2)
  have hclosure : (0, p.2) ∈ closure (cylinder n 1) := by
    rw [cylinder, closure_prod_eq, closure_Ioo (ne_of_lt (zero_lt_one : (0 : ℝ) < 1))]
    exact ⟨⟨le_rfl, zero_le_one⟩, subset_closure hp.2⟩
  let _ : NeBot l := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hTrace : Tendsto f l (𝓝 (0 : Vec d)) := ht p.2 hp.2
  have hLeft : Tendsto (fun q => ‖f p - f q‖) l (𝓝 ‖f p‖) := by
    simpa only [sub_zero] using
      (((tendsto_const_nhds : Tendsto (fun _ : Point n => f p) l (𝓝 (f p))).sub hTrace).norm)
  have hC : Continuous (jointDist p) := by unfold jointDist; fun_prop
  have hRight : Tendsto (fun q => (cylHolder α 1 f).toReal * jointDist p q ^ (α : ℝ))
      l (𝓝 ((cylHolder α 1 f).toReal * p.1 ^ (α : ℝ))) := by
    have h : Continuous (fun q : Point n => (cylHolder α 1 f).toReal * jointDist p q ^ (α : ℝ)) :=
      continuous_const.mul (hC.rpow_const (fun _ => Or.inr α.coe_nonneg))
    simpa only [jointDist, sub_zero, sub_self, norm_zero, add_zero, abs_of_pos hp.1.1] using
      (h.continuousWithinAt (s := cylinder n 1) (x := (0, p.2))).tendsto
  apply le_of_tendsto_of_tendsto hLeft hRight
  filter_upwards [self_mem_nhdsWithin (s := cylinder n 1) (a := (0, p.2))] with q hq
  exact norm_sub_le_cylHolder_mul_on hf hp hq

private theorem degree_one_weighted_sup_le {n d : ℕ} (z : Point n → Vec d) :
    cylSup 1 (fun p : Point n => p.1 • z p) ≤ cylSup 1 z := by
  unfold cylSup
  refine iSup_le fun p => ?_
  refine (ENNReal.ofReal_le_ofReal ?_).trans
    (le_iSup (fun q : cylinder n 1 => ENNReal.ofReal ‖z q.val‖) p)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos p.2.1.1]
  exact mul_le_of_le_one_left (norm_nonneg _) p.2.1.2.le

/-- Proposition 4.3 of the manuscript, for all positive normal and tangential
dimensions and every finite-dimensional real inner-product target. -/
theorem proposition_4_3_proved : proposition_4_3 := by
  apply degree_one_proposition_of_euclidean
  intro k n hk hn α hα hα₁
  obtain ⟨C₁, hC₁⟩ := exists_degree_one_flux_one_flat n α hα hα₁
  obtain ⟨Cg, hCg⟩ := exists_degree_one_height_interior_estimate k n hk hn α hα hα₁
  obtain ⟨Ch, hCh⟩ := exists_degree_one_quadratic_interior_estimate k n hk hn α hα hα₁
  obtain ⟨Cr, hCr⟩ := exists_degree_one_weighted_ray_estimate n
  let T : ℝ≥0 := max 6 C₁
  let A₀ := Cg * (1 + T)
  let H₀ := Ch * (1 + A₀)
  refine ⟨Cr * (A₀ + H₀), ?_⟩
  intro d z f hz hzB hf hEq hWeak R B rDz rSqHess
  let M : ℝ≥0 := (cylSup 1 (fun p : Point n => p.1 • z p)).toNNReal
  let K : ℝ≥0 := (cylHolder α 1 f).toNNReal
  let A := A₀ * (M + K)
  let H := H₀ * (M + K)
  let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
  let U : Set (Vec (k + n)) := Metric.ball 0 1
  let O : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
  let O' : Set (Vec (k + n)) := Metric.ball 0 (23 / 32)
  let W (i : Fin k) (x : Vec (k + n)) := (L x).1 i • z (‖(L x).1‖, (L x).2)
  let Q (x : Vec (k + n)) := ∑ i : Fin k, x (Fin.castAdd n i) • W i x
  let F (i : Fin k) (x : Vec (k + n)) :=
    ((L x).1 i / ‖(L x).1‖ ^ 2) • f (‖(L x).1‖, (L x).2)
  have hTrace := degree_one_forcing_zero_spine hk hn hα hα₁ hz hzB hf hEq hWeak
  have hDecay (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ) := by
    simpa only [K, ENNReal.coe_toNNReal_eq_toReal] using degree_one_forcing_decay hf hTrace p hp
  have hK : (K : ℝ≥0∞) = cylHolder α 1 f := ENNReal.coe_toNNReal hf.ne
  have hMS := (degree_one_weighted_sup_le z).trans_lt hzB
  have hM : (M : ℝ≥0∞) = cylSup 1 (fun p : Point n => p.1 • z p) :=
    ENNReal.coe_toNNReal hMS.ne
  have hMB : ∀ p ∈ cylinder n 1, ‖p.1 • z p‖ ≤ (M : ℝ) := by
    intro p hp
    simpa only [M, ENNReal.coe_toNNReal_eq_toReal] using norm_le_toReal_cylSup hMS hp
  have hF : cylHolder α 1 f ≤ (K : ℝ≥0∞) := hK.ge
  have hJ (i : Fin k) : ∃ J : Fin (k + n) → Vec (k + n) → Vec d,
      (∀ j, HolderOnWith (T * K) α (J j) U ∧
        ∀ x ∈ U, ‖J j x‖ ≤ ((T * K : ℝ≥0) : ℝ)) ∧
      ∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
        (∫ x in U, φ x • F i x) =
          -(∫ x in U, ∑ j : Fin (k + n), fderiv ℝ φ x (EuclideanSpace.single j 1) • J j x) := by
    by_cases hk₁ : k = 1
    · subst k
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      obtain ⟨J, hB, hW⟩ := hC₁ d K f hF hDecay
      have hm : C₁ * K ≤ T * K := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
      exact ⟨J, fun j => ⟨(hB j).1.mono_const hm,
        fun x hx => ((hB j).2 x hx).trans (NNReal.coe_le_coe.mpr hm)⟩, hW⟩
    · have hk₂ : 2 ≤ k := by omega
      obtain ⟨hB, hW⟩ := degree_one_tensor_flux_on_flat_ball hk₂ hα hα₁ f hF hTrace hDecay i
      have hm : 6 * K ≤ T * K := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
      have hkm : K ≤ T * K := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right ((show (1 : ℝ≥0) ≤ 6 by norm_num).trans (le_max_left _ _))
            (show 0 ≤ K from zero_le)
      exact ⟨_, fun j => ⟨(hB j).1.mono_const hm,
        fun x hx => ((hB j).2 x hx).trans (NNReal.coe_le_coe.mpr hkm)⟩, hW⟩
  have hA : Cg * (M + T * K) ≤ A := by
    have hm : M ≤ M + K := le_add_of_nonneg_right zero_le
    have hk' : K ≤ M + K := le_add_of_nonneg_left zero_le
    calc
      _ ≤ Cg * ((M + K) + T * (M + K)) := by gcongr
      _ = A := by dsimp [A, A₀]; ring
  have hHeight := hCg d M (T * K) z f hz hzB hMB hf hEq hWeak hJ
  have hW (i : Fin k) : ContDiffOn ℝ 1 (W i) O ∧ (∀ x ∈ O, ‖W i x‖ ≤ (M : ℝ)) ∧
      (∀ x ∈ O, ‖fderiv ℝ (W i) x‖ ≤ (A : ℝ)) ∧
      HolderOnWith A α (fderiv ℝ (W i)) O := by
    obtain ⟨hreg, hsz, hd, hh⟩ := hHeight i
    exact ⟨hreg, hsz, fun x hx => (hd x hx).trans (NNReal.coe_le_coe.mpr hA), hh.mono_const hA⟩
  have hH : Ch * (M + A + K) = H := by
    dsimp [A, H, H₀]; ring
  obtain ⟨hQ, hQD, hQHolder, hQEq⟩ := hCh d M A K z f hz hzB hMB hF hDecay hEq hWeak hW
  change ∀ x, Q x = ‖(L x).1‖ ^ 2 • z (‖(L x).1‖, (L x).2) at hQEq
  let i : Fin k := ⟨0, by omega⟩
  let J : Point n →L[ℝ] Vec (k + n) := flatRadialRay i
  have hZ : ContDiffOn ℝ 2 z (cylinder n (1 / 2)) :=
    hz.mono (Set.prod_mono (Set.Ioo_subset_Ioo le_rfl (by norm_num))
      (Metric.ball_subset_ball (by norm_num)))
  have hCoord (p : Point n) : (L (J p)).1 i = p.1 := flatRadialRay_coordinate i p
  have hZero : ∀ y ∈ Metric.ball 0 (1 / 2), W i (J (0, y)) = 0 := by
    intro y hy
    change (L (J (0, y))).1 i • z (‖(L (J (0, y))).1‖, (L (J (0, y))).2) = _
    rw [hCoord, zero_smul]
  have hWEq : EqOn (fun p : Point n => p.1 • z p) (W i ∘ J) (cylinder n (1 / 2)) := by
    intro p hp
    change p.1 • z p = (L (J p)).1 i • z (‖(L (J p)).1‖, (L (J p)).2)
    rw [hCoord, show (‖(L (J p)).1‖, (L (J p)).2) = p from
      flatRadialRay_to_cylinder i p hp.1.1.le]
  have hRayQ : EqOn (fun p : Point n => p.1 • p.1 • z p) (Q ∘ J) (cylinder n (1 / 2)) := by
    intro p hp
    have hy : (‖(L (J p)).1‖, (L (J p)).2) = p := flatRadialRay_to_cylinder i p hp.1.1.le
    have hr : ‖(L (J p)).1‖ = p.1 := congrArg Prod.fst hy
    change p.1 • p.1 • z p = Q (J p)
    rw [hQEq, hy, hr, pow_two, mul_smul]
  have hQD' : ∀ x ∈ O', ‖fderiv ℝ (fderiv ℝ Q) x‖ ≤ (H : ℝ) := by
    simpa only [hH] using hQD
  have hQHolder' : HolderOnWith H α (fderiv ℝ (fderiv ℝ Q)) O' := by
    simpa only [hH] using hQHolder
  obtain ⟨hEst, hGT, hHT⟩ := hCr i α A H hα z (W i) Q hZ (hW i).1
    hQ (hW i).2.2.1 (hW i).2.2.2 hQD' hQHolder' hZero hWEq hRayQ
  refine ⟨fun y hy => hTrace y (Metric.ball_subset_ball (by norm_num : (1 / 2 : ℝ) ≤ 1) hy),
    ?_, hGT, hHT⟩
  have hCast : ((Cr * (A + H) : ℝ≥0) : ℝ≥0∞) =
      (↑(Cr * (A₀ + H₀)) : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 (fun p : Point n => p.1 • z p)) := by
    rw [← hK, ← hM, ← ENNReal.coe_add, ← ENNReal.coe_mul]
    congr 1
    dsimp [A, H]
    ring
  exact hEst.trans_eq hCast

end Schauder
