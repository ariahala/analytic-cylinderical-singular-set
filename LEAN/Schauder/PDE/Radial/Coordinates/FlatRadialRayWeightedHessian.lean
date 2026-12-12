import Schauder.PDE.Radial.Coordinates.FlatRadialRay
import Schauder.Analysis.Holder.CoordinateArrayBounds
import Schauder.Analysis.Calculus.CoordinateProductHessian
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian

namespace Schauder

open Set Filter
open scoped BigOperators NNReal ENNReal Topology

/-- The second-derivative estimate for the Cartesian coordinate product and
the first-derivative estimate give the weighted Hessian estimate on the ray. -/
theorem cylHolder_weightedHessian_le_of_flatRadialRay {k n d : ℕ} (i : Fin k)
    (α A H : ℝ≥0) (v : Point n → Vec d) (V W : Vec (k + n) → Vec d)
    {S T : Set (Vec (k + n))} (hS : IsOpen S) (hT : IsOpen T)
    (hSv : MapsTo (flatRadialRay i) (cylinder n (1 / 2)) S)
    (hTw : MapsTo (flatRadialRay i) (cylinder n (1 / 2)) T)
    (hv : ContDiffOn ℝ 2 v (cylinder n (1 / 2)))
    (hV : ContDiffOn ℝ 1 V S) (hW : ContDiffOn ℝ 2 W T)
    (hVbound : ∀ x ∈ S, ‖fderiv ℝ V x‖ ≤ (A : ℝ))
    (hWbound : ∀ x ∈ T, ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ (H : ℝ))
    (hVholder : HolderOnWith A α (fderiv ℝ V) S)
    (hWholder : HolderOnWith H α (fderiv ℝ (fderiv ℝ W)) T)
    (hVeq : EqOn v (V ∘ flatRadialRay i) (cylinder n (1 / 2)))
    (hWeq : EqOn (fun p : Point n => p.1 • v p)
      (W ∘ flatRadialRay i) (cylinder n (1 / 2))) :
    cylHolder α (1 / 2) (weightedHessian v) ≤
      (((∑ _ : Fin (n + 1), ∑ _ : Fin (n + 1), (H + 2 * A)) +
        (∑ _ : Fin (n + 1), ∑ _ : Fin (n + 1), (H + 2 * A)) : ℝ≥0) : ℝ≥0∞) := by
  let J : Point n →L[ℝ] Vec (k + n) := flatRadialRay i
  let D := cylinder n (1 / 2)
  let e := coordDir n
  let l : Point n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  let a (j : Fin (n + 1)) (p : Point n) := fderiv ℝ V (J p) (J (e j))
  let b (j m : Fin (n + 1)) (p : Point n) :=
    fderiv ℝ (fderiv ℝ W) (J p) (J (e j)) (J (e m))
  let C := H + 2 * A
  have hD : IsOpen D := isOpen_Ioo.prod Metric.isOpen_ball
  have hn (j : Fin (n + 1)) : ‖J (e j)‖ = 1 := norm_flatRadialRay_coordDir i j
  have hl (j : Fin (n + 1)) : ‖l (e j)‖ ≤ 1 := by
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [l, e, coordDir, radialDir]
    · simp [l, e, coordDir, tangentDir]
  have hfirst (j : Fin (n + 1)) (p : Point n) (hp : p ∈ D) :
      fderiv ℝ v p (e j) = a j p := by
    have heq : v =ᶠ[𝓝 p] V ∘ J := by
      filter_upwards [hD.mem_nhds hp] with q hq using hVeq hq
    have hAt : DifferentiableAt ℝ V (J p) :=
      (hV.contDiffAt (hS.mem_nhds (hSv hp))).differentiableAt (by decide)
    have hf := (hAt.hasFDerivAt.comp p J.hasFDerivAt).fderiv
    simp only [a, heq.fderiv_eq, hf, ContinuousLinearMap.comp_apply]
  have hsecond (j m : Fin (n + 1)) (p : Point n) (hp : p ∈ D) :
      fderiv ℝ (fderiv ℝ (fun q => l q • v q)) p (e j) (e m) = b j m p := by
    have hEq₁ (q : Point n) (hq : q ∈ D) :
        fderiv ℝ (fun q => l q • v q) q = fderiv ℝ (W ∘ J) q := by
      have heq : (fun q => l q • v q) =ᶠ[𝓝 q] W ∘ J := by
        filter_upwards [hD.mem_nhds hq] with q hq using hWeq hq
      exact heq.fderiv_eq
    have hEq₂ : fderiv ℝ (fun q => l q • v q) =ᶠ[𝓝 p] fderiv ℝ (W ∘ J) := by
      filter_upwards [hD.mem_nhds hp] with q hq using hEq₁ q hq
    rw [hEq₂.fderiv_eq]
    exact fderiv_fderiv_comp_clm_apply_of_contDiffAt J W p (e j) (e m)
      (hW.contDiffAt (hT.mem_nhds (hTw hp)))
  let entry (j m : Fin (n + 1)) (p : Point n) :=
    p.1 • dirDeriv (e j) (dirDeriv (e m) v) p
  have hentry (j m : Fin (n + 1)) (p : Point n) (hp : p ∈ D) :
      entry j m p = b j m p - l (e j) • a m p - l (e m) • a j p := by
    have hAt := hv.contDiffAt (hD.mem_nhds hp)
    have h := coordinateProduct_weighted_hessian l v p (e j) (e m) hAt
    have hp₁ : l p = p.1 := rfl
    dsimp only at h
    simpa only [entry, hp₁, dirDeriv_dirDeriv_eq_secondFDeriv hAt,
      hfirst _ p hp, hsecond _ _ p hp] using h
  have hab (j : Fin (n + 1)) (p : Point n) (hp : p ∈ D) : ‖a j p‖ ≤ (A : ℝ) := by
    have h := (fderiv ℝ V (J p)).le_opNorm (J (e j))
    simpa only [a, hn, mul_one] using h.trans
      (mul_le_mul_of_nonneg_right (hVbound _ (hSv hp)) (norm_nonneg _))
  have hbb (j m : Fin (n + 1)) (p : Point n) (hp : p ∈ D) : ‖b j m p‖ ≤ (H : ℝ) := by
    let B := fderiv ℝ (fderiv ℝ W) (J p)
    have h := (B (J (e j))).le_opNorm (J (e m))
    have hg := B.le_opNorm (J (e j))
    simp only [hn, mul_one] at h hg
    exact h.trans (hg.trans (hWbound _ (hTw hp)))
  have hdist (p q : Point n) : dist (J p) (J q) ^ (α : ℝ) ≤ jointDist p q ^ (α : ℝ) :=
    Real.rpow_le_rpow dist_nonneg (dist_flatRadialRay_le_jointDist i p q) α.coe_nonneg
  have hai (j : Fin (n + 1)) (p q : Point n) (hp : p ∈ D) (hq : q ∈ D) :
      ‖a j p - a j q‖ ≤ (A : ℝ) * jointDist p q ^ (α : ℝ) := by
    let F := fderiv ℝ V (J p) - fderiv ℝ V (J q)
    have hF : ‖F‖ ≤ (A : ℝ) * jointDist p q ^ (α : ℝ) :=
      (by simpa only [F, dist_eq_norm] using hVholder.dist_le (hSv hp) (hSv hq) :
        ‖F‖ ≤ (A : ℝ) * dist (J p) (J q) ^ (α : ℝ)).trans
          (mul_le_mul_of_nonneg_left (hdist p q) A.coe_nonneg)
    have h := F.le_opNorm (J (e j))
    simp only [hn, mul_one] at h
    exact h.trans hF
  have hbi (j m : Fin (n + 1)) (p q : Point n) (hp : p ∈ D) (hq : q ∈ D) :
      ‖b j m p - b j m q‖ ≤ (H : ℝ) * jointDist p q ^ (α : ℝ) := by
    let F := fderiv ℝ (fderiv ℝ W) (J p) - fderiv ℝ (fderiv ℝ W) (J q)
    have hF : ‖F‖ ≤ (H : ℝ) * jointDist p q ^ (α : ℝ) :=
      (by simpa only [F, dist_eq_norm] using hWholder.dist_le (hTw hp) (hTw hq) :
        ‖F‖ ≤ (H : ℝ) * dist (J p) (J q) ^ (α : ℝ)).trans
          (mul_le_mul_of_nonneg_left (hdist p q) H.coe_nonneg)
    have h := (F (J (e j))).le_opNorm (J (e m))
    have hg := F.le_opNorm (J (e j))
    simp only [hn, mul_one] at h hg
    exact (h.trans hg).trans hF
  have htri (j m : Fin (n + 1)) (x y z : Vec d) :
      ‖x - l (e j) • y - l (e m) • z‖ ≤ ‖x‖ + ‖y‖ + ‖z‖ := by
    calc
      _ ≤ ‖x - l (e j) • y‖ + ‖l (e m) • z‖ := norm_sub_le _ _
      _ ≤ ‖x‖ + ‖l (e j) • y‖ + ‖l (e m) • z‖ :=
        add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ _ := by
        simp only [norm_smul]
        exact add_le_add
          (add_le_add le_rfl (by simpa only [one_mul] using
            mul_le_mul_of_nonneg_right (hl j) (norm_nonneg y)))
          (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hl m) (norm_nonneg z))
  have hs (j m : Fin (n + 1)) (p : Point n) (hp : p ∈ D) : ‖entry j m p‖ ≤ (C : ℝ) := by
    rw [hentry j m p hp]
    have h := (htri j m (b j m p) (a m p) (a j p)).trans
      (add_le_add (add_le_add (hbb j m p hp) (hab m p hp)) (hab j p hp))
    exact h.trans_eq (by dsimp [C]; push_cast; ring)
  have hi (j m : Fin (n + 1)) (p q : Point n) (hp : p ∈ D) (hq : q ∈ D) :
      ‖entry j m p - entry j m q‖ ≤ (C : ℝ) * jointDist p q ^ (α : ℝ) := by
    rw [hentry j m p hp, hentry j m q hq]
    rw [show b j m p - l (e j) • a m p - l (e m) • a j p -
        (b j m q - l (e j) • a m q - l (e m) • a j q) =
      (b j m p - b j m q) - l (e j) • (a m p - a m q) -
        l (e m) • (a j p - a j q) by simp only [smul_sub]; abel]
    have h := (htri j m _ _ _).trans
      (add_le_add (add_le_add (hbi j m p q hp hq) (hai m p q hp hq)) (hai j p q hp hq))
    exact h.trans_eq (by dsimp [C]; push_cast; ring)
  apply cylHolder_piLp_two_le_of_pointwise α (1 / 2)
    (fun j p => WithLp.toLp 2 (fun m => entry j m p))
    (fun _ => ∑ _ : Fin (n + 1), C) (fun _ => ∑ _ : Fin (n + 1), C)
  · intro j p hp
    apply (norm_piLp_two_le_sum _).trans
    push_cast
    exact Finset.sum_le_sum (fun m _ => hs j m p hp)
  · intro j p hp q hq
    apply (norm_piLp_two_le_sum _).trans
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun m _ => hi j m p q hp hq)

end Schauder
