import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalResidualJets
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevJet
import Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds

/-! # Separating the frozen values in the physical Euclidean jets -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff ENNReal

variable {d n : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The radial and spine columns of the affine center of the tangent cylinder. -/
noncomputable def frozenCenterDerivative (L : Vec n →L[ℝ] Vec d) (a : Vec d) : Point n →L[ℝ] Vec d :=
  L.comp (ContinuousLinearMap.snd ℝ ℝ (Vec n)) + (ContinuousLinearMap.fst ℝ ℝ (Vec n)).smulRight a

theorem frozenCenterDerivative_apply (L : Vec n →L[ℝ] Vec d) (a : Vec d) (x : Point n) :
    frozenCenterDerivative L a x = L x.2 + x.1 • a := rfl

theorem norm_frozenCenterDerivative_le (L : Vec n →L[ℝ] Vec d) (a : Vec d) :
    ‖frozenCenterDerivative L a‖ ≤ ‖L‖ + ‖a‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro x
  rw [frozenCenterDerivative_apply]
  apply (norm_add_le _ _).trans
  rw [norm_smul,add_mul]
  exact add_le_add ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg _)))
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg _))

theorem norm_frozenCenterDerivative_sub_le (L L' : Vec n →L[ℝ] Vec d) (a a' : Vec d) :
    ‖frozenCenterDerivative L a - frozenCenterDerivative L' a'‖ ≤ ‖L-L'‖ + ‖a-a'‖ := by
  have he : frozenCenterDerivative L a - frozenCenterDerivative L' a' = frozenCenterDerivative (L-L') (a-a') := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply,frozenCenterDerivative_apply,smul_sub]
    abel
  rw [he]
  exact norm_frozenCenterDerivative_le _ _

theorem hasFDerivAt_annularFrozenCenter (c p : Point n) (a₀ : Vec d) (L : Vec n →L[ℝ] Vec d) (a : Vec d) :
    HasFDerivAt (annularFrozenCenter c a₀ L a) (frozenCenterDerivative L a) p := by
  have he : annularFrozenCenter c a₀ L a = fun x => (a₀ - L c.2) + frozenCenterDerivative L a x := by
    funext x
    simp only [annularFrozenCenter,frozenCenterDerivative_apply,map_sub]
    abel
  rw [he]
  exact (frozenCenterDerivative L a).hasFDerivAt.const_add _

/-- The first center jet retains its constant affine differential. All higher frozen
center jets are zero. The index j is the radial weight, one less than the derivative order. -/
noncomputable def frozenCenterJet (L : Vec n →L[ℝ] Vec d) (a : Vec d) :
    (j : ℕ) → (Point n [×(j+1)]→L[ℝ] Vec d)
  | 0 => (continuousMultilinearCurryFin1 ℝ (Point n) (Vec d)).symm (frozenCenterDerivative L a)
  | _+1 => 0

/-- The frozen label is constant in the base. -/
noncomputable def frozenLabelJet (n : ℕ) (b : B) : (j : ℕ) → (Point n [×j]→L[ℝ] B)
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℝ _ b
  | _+1 => 0

theorem weighted_iteratedFDeriv_annularFrozenCenter (c p : Point n) (a₀ : Vec d) (L : Vec n →L[ℝ] Vec d)
    (a : Vec d) (j : ℕ) :
    p.1 ^ j • iteratedFDeriv ℝ (j+1) (annularFrozenCenter c a₀ L a) p = frozenCenterJet L a j := by
  cases j with
  | zero =>
    simp only [pow_zero,one_smul]
    apply ContinuousMultilinearMap.ext
    intro m
    rw [iteratedFDeriv_one_apply,(hasFDerivAt_annularFrozenCenter c p a₀ L a).fderiv]
    rfl
  | succ j =>
    have he : annularFrozenCenter c a₀ L a = fun x => (a₀ - L c.2) + frozenCenterDerivative L a x := by
      funext x
      simp only [annularFrozenCenter,frozenCenterDerivative_apply,map_sub]
      abel
    rw [he,fun_iteratedFDeriv_add_apply contDiffAt_const (frozenCenterDerivative L a).contDiff.contDiffAt,
      iteratedFDeriv_const_of_ne (by omega) _,iteratedFDeriv_linear_of_two_le _ _ (by omega)]
    simp [frozenCenterJet]

theorem weighted_iteratedFDeriv_const_label (p : Point n) (b : B) (j : ℕ) :
    p.1 ^ j • iteratedFDeriv ℝ j (fun _ : Point n => b) p = frozenLabelJet n b j := by
  cases j with
  | zero =>
    simp only [pow_zero,one_smul]
    apply ContinuousMultilinearMap.ext
    intro e
    simp [frozenLabelJet]
  | succ j => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) b]; simp [frozenLabelJet]

set_option cleanup.letToHave false in
/-- Explicitly subtract the constant frozen values in the five weighted Euclidean jets. -/
theorem PhysicalAnnularGaugeBounds.sub_frozen
    {c : Point n} {G : Point n → Vec d × B} {a₀ a : Vec d} {L : Vec n →L[ℝ] Vec d} {b : B} {α M : ℝ}
    (h : PhysicalAnnularGaugeBounds c G a₀ L a b α M) (hs : ContDiffOn ℝ ∞ G (physicalAnnularBaseBall c)) :
    (∀ j ≤ 1, physicalAnnularHolderNorm c.2 c.1 α (fun p : Point n =>
      p.1^j • iteratedFDeriv ℝ (j+1) (fun x => (G x).1) p - frozenCenterJet L a j) ≤ ENNReal.ofReal M) ∧
    ∀ j ≤ 2, physicalAnnularHolderNorm c.2 c.1 α (fun p : Point n =>
      p.1^j • iteratedFDeriv ℝ j (fun x => (G x).2) p - frozenLabelJet n b j) ≤ ENNReal.ofReal M := by
  constructor
  · intro j hj
    apply (physicalAnnularHolderNorm_congr (c := c) ?_).le.trans (h.1 j hj)
    intro p hp
    dsimp only
    rw [fun_iteratedFDeriv_sub_apply ((hs.fst.contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp))
      ((contDiff_annularFrozenCenter c a₀ L a).contDiffAt.of_le (by simp)),
      smul_sub,weighted_iteratedFDeriv_annularFrozenCenter]
  · intro j hj
    apply (physicalAnnularHolderNorm_congr (c := c) ?_).le.trans (h.2 j hj)
    intro p hp
    dsimp only
    rw [fun_iteratedFDeriv_sub_apply ((hs.snd.contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp))
      contDiffAt_const,smul_sub,weighted_iteratedFDeriv_const_label]

end Schauder.Analyticity
