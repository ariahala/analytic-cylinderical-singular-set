import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationAngularBlocks
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationBlockNorms
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJets

/-! # Dilation of the initial mixed estimate to the unit cylinder -/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private theorem cylSupOn_le_cylSup_of_subset {E : Type*} [NormedAddCommGroup E]
    {D : Set (Point n)} {R : ℝ} (hD : D ⊆ cylinder n R) (u : Point n → E) :
    cylSupOn D u ≤ cylSup R u :=
  iSup_le fun p => le_iSup_of_le (⟨p.val,hD p.property⟩ : cylinder n R) le_rfl

/-- A dilation by at most one decreases the unweighted joint Hölder norm of
the pullback on any cylinder that fits in the original domain. -/
theorem cylHolder_spineRescale_le_of_fit {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) {ρ r R : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (y : Vec n)
    (hfit : ‖y‖ + ρ*r ≤ R) (u : Point n → E) :
    cylHolder α r (u ∘ spineRescale y ρ) ≤ cylHolder α R u := by
  rw [cylHolder_spineRescale y hρ]
  have hD := (mapsTo_spineRescale_cylinder y hρ hfit).image_subset
  apply add_le_add (cylSupOn_le_cylSup_of_subset hD u)
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  let p' : cylinder n R := ⟨p,hD p.property⟩
  let q' : cylinder n R := ⟨q,hD q.property⟩
  have hne : p' ≠ q' := fun h => hpq (Subtype.ext (congrArg (fun x : cylinder n R => x.val) h))
  refine le_iSup_of_le p' (le_iSup_of_le q' (le_iSup_of_le hne ?_))
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_of_le_one_left (div_nonneg (norm_nonneg _)
    (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))
    (Real.rpow_le_one hρ.le hρ₁ α.coe_nonneg)

/-- The three anchor norms scale with exactly one inverse power of the
physical radius. -/
theorem physicalAnchor_spineRescale_le {E₀ E₁ E₂ : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (y : Vec n) {ρ R : ℝ} (hρ : 0 < ρ) (hfit : ‖y‖ + ρ ≤ R)
    (zH : Point n → E₀) (z0 : Point n → E₁) (z1 : Point n → E₂) :
    let T := spineRescale y ρ
    cylSup 1 (fun p => ρ⁻¹ • zH (T p)) + cylSup 1 (fun p => ρ⁻¹ • z0 (T p)) +
      cylSup 1 (fun p => p.1 • z1 (T p)) ≤
      ENNReal.ofReal (ρ⁻¹) * (cylSup R zH + cylSup R z0 + cylSup R (fun p => p.1 • z1 p)) := by
  intro T
  have hr (p : Point n) : p.1 • z1 (T p) = ρ⁻¹ • (((fun x : Point n => x.1 • z1 x) ∘ T) p) := by
    change p.1 • z1 (T p) = ρ⁻¹ • ((ρ*p.1) • z1 (T p))
    rw [smul_smul, inv_mul_cancel_left₀ hρ.ne']
  simp_rw [hr]
  change cylSup 1 (fun p => ρ⁻¹ • (zH ∘ T) p) + cylSup 1 (fun p => ρ⁻¹ • (z0 ∘ T) p) +
    cylSup 1 (fun p => ρ⁻¹ • ((fun p : Point n => p.1 • z1 p) ∘ T) p) ≤ _
  have hD := (mapsTo_spineRescale_cylinder y hρ (by simpa only [mul_one] using hfit :
    ‖y‖ + ρ*1 ≤ R)).image_subset
  simp only [cylSup_smul,T,cylSup_spineRescale y hρ,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),
    ← mul_add]
  exact mul_le_mul_right (add_le_add (add_le_add (cylSupOn_le_cylSup_of_subset hD zH)
    (cylSupOn_le_cylSup_of_subset hD z0)) (cylSupOn_le_cylSup_of_subset hD _)) _

set_option maxHeartbeats 800000 in
/-- Pull back a physical mixed-norm estimate and its angular witnesses to a unit
cylinder. The two height fields have homogeneity one and the label has
homogeneity zero. -/
theorem cylMinimalXOn_spineRescale_le
    (A : LinkAtlas l Γ) (hs : 2 ≤ s) (k : ℕ) (α : ℝ≥0)
    (y : Vec n) {ρ R : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hfit : ‖y‖ + ρ ≤ R)
    (zH : Point n → LinkSobolev A s) (z0 : Point n → Vec d)
    (z1 : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s)
    (hzH : ContDiffOn ℝ 2 zH (cylinder n R))
    (hz0 : ContDiffOn ℝ 2 z0 (cylinder n R)) (hz1 : ContDiffOn ℝ 2 z1 (cylinder n R))
    (hblocks : ∀ p ∈ cylinder n R,
      has_cone_angular_blocks A hs zH (fun x => x.1⁻¹ • zH x) p (U p) (M p) (H p)) :
    let T := spineRescale y ρ
    let ZH := fun p => ρ⁻¹ • zH (T p)
    let Z0 := fun p => ρ⁻¹ • z0 (T p)
    let Z1 := z1 ∘ T
    (∀ p ∈ cylinder n 1,
      has_cone_angular_blocks A hs ZH (fun x => x.1⁻¹ • ZH x) p (U (T p)) (M (T p)) (H (T p))) ∧
    cylMinimalXOn A k α 1 (cylinder n 1) ZH Z0 Z1 (U ∘ T) (M ∘ T) (H ∘ T) ≤
      cylMinimalXOn A k α 1 (cylinder n R) zH z0 z1 U M H := by
  intro T ZH Z0 Z1
  have hfit' : ‖y‖ + ρ*1 ≤ R := by simpa only [mul_one] using hfit
  have hmap := mapsTo_spineRescale_cylinder y hρ hfit'
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hQ : (fun p : Point n => p.1⁻¹ • ZH p) = (fun p : Point n => p.1⁻¹ • zH p) ∘ T := by
    funext p
    change p.1⁻¹ • ρ⁻¹ • zH (T p) = (ρ*p.1)⁻¹ • zH (T p)
    rw [smul_smul,mul_inv_rev]
  constructor
  · intro p hp
    rw [hQ]
    exact (has_cone_angular_blocks_spineRescale_iff A hs y hρ.ne'
      ((hzH.contDiffAt (hOpen.mem_nhds (hmap hp))).differentiableAt (by norm_num))
      (U (T p)) (M (T p)) (H (T p))).mpr (hblocks _ (hmap hp))
  have hpull {E : Type} [NormedAddCommGroup E] (u v : Point n → E)
      (h : EqOn v (u ∘ T) (cylinder n 1)) : cylHolder α 1 v ≤ cylHolder α R u :=
    (cylHolder_congr α 1 h).trans_le (cylHolder_spineRescale_le_of_fit α hρ hρ₁ y hfit' u)
  simp only [cylMinimalXOn,cylScaledHolderOn_one_cylinder]
  refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact hpull _ _ (fun p _ => congrFun hQ p)
  · apply hpull
    intro p hp
    change WithLp.toLp 2 (cylGradient ZH p, U (T p)) = WithLp.toLp 2 (cylGradient zH (T p), U (T p))
    rw [cylGradient_spineRescale y hρ.ne' ((hzH.contDiffAt
      (hOpen.mem_nhds (hmap hp))).differentiableAt (by norm_num))]
  · apply hpull
    intro p hp
    change WithLp.toLp 2 (weightedHessian ZH p, _) = WithLp.toLp 2 (weightedHessian zH (T p), _)
    rw [weightedHessian_spineRescale y hρ.ne' (hzH.contDiffAt (hOpen.mem_nhds (hmap hp)))]
    rfl
  · exact hpull _ _ (fun _ hp => cylGradient_spineRescale y hρ.ne'
      ((hz0.contDiffAt (hOpen.mem_nhds (hmap hp))).differentiableAt (by norm_num)))
  · exact hpull _ _ (fun _ hp => weightedHessian_spineRescale y hρ.ne'
      (hz0.contDiffAt (hOpen.mem_nhds (hmap hp))))
  · exact hpull _ _ (fun _ _ => rfl)
  · exact hpull _ _ (fun _ hp => rCylGradient_spineRescale y hρ.ne'
      ((hz1.contDiffAt (hOpen.mem_nhds (hmap hp))).differentiableAt (by norm_num)))
  · exact hpull _ _ (fun _ hp => rSqCylHessian_spineRescale y hρ.ne'
      (hz1.contDiffAt (hOpen.mem_nhds (hmap hp))))

end Schauder.Analyticity
