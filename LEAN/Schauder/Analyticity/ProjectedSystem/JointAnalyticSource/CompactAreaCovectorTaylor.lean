import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded

/-! # A uniform Taylor bound over a compact set of parameters -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Topology

variable {P X Y : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Restrict a derivative on the product to the varying jet slot. -/
private noncomputable def jetSlotL : ((P × X) →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y) :=
  (compL ℝ X (P × X) Y).flip (inr ℝ P X)

private theorem hasFDerivAt_jetSlot {F : P × X → Y} {p : P} {x : X}
    (hF : DifferentiableAt ℝ F (p,x)) :
    HasFDerivAt (fun z => F (p,z)) (jetSlotL (fderiv ℝ F (p,x))) x :=
  hF.hasFDerivAt.comp x (hasFDerivAt_prodMk_right p x)

/-- On one common jet ball, the affine Taylor remainder of a jointly
`C²` family has a differential that vanishes linearly at the model and
is Lipschitz with the same constant. -/
theorem exists_uniform_taylorRemainder_hasFDerivAt_bound {K : Set P} (hK : IsCompact K)
    (F : P × X → Y) (hF : ∀ p ∈ K, ContDiffAt ℝ 2 F (p,0)) :
    let R := fun p a => F (p,a) - F (p,0) - fderiv ℝ (fun x => F (p,x)) 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ DR : P → X → X →L[ℝ] Y, ∀ p ∈ K,
      (∀ a ∈ ball 0 ρ, HasFDerivAt (R p) (DR p a) a) ∧
      (∀ a ∈ ball 0 ρ, ‖DR p a‖ ≤ C * ‖a‖) ∧
      (∀ a ∈ ball 0 ρ, ∀ b ∈ ball 0 ρ, ‖DR p a - DR p b‖ ≤ C * ‖a-b‖) := by
  intro R
  let D (z : P × X) : X →L[ℝ] Y := jetSlotL (fderiv ℝ F z)
  have hD {z : P × X} (hz : ContDiffAt ℝ 2 F z) : ContDiffAt ℝ 1 D z :=
    (jetSlotL : ((P × X) →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y)).contDiff.contDiffAt.comp
      z (hz.fderiv_right_succ (n := 1))
  let D' : (P × X) → (P × X) →L[ℝ] (X →L[ℝ] Y) := fderiv ℝ D
  have hD' (p : P) (hp : p ∈ K) : ContinuousAt D' (p,0) :=
    ((hD (hF p hp)).fderiv_right_succ (n := 0)).continuousAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (f := fun p => D' (p,0)) (fun p hp => by
    have hmodel : ContinuousAt (fun q : P => (q, (0 : X))) p :=
      continuousAt_id.prodMk continuousAt_const
    exact ((hD' p hp).comp (f := fun q : P => (q, (0 : X))) hmodel).continuousWithinAt)
  let C := max B 0 + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let good := {z : P × X | ContDiffAt ℝ 2 F z ∧ ‖D' z‖ < C}
  have hGood : good ∈ (𝓝ˢ K) ×ˢ 𝓝 (0 : X) := by
    refine hK.mem_nhdsSet_prod_of_forall (fun p hp => ?_)
    rw [← nhds_prod_eq]
    have hn : ContinuousAt (fun z => ‖D' z‖) (p,0) :=
      (continuous_norm (E := (P × X) →L[ℝ] (X →L[ℝ] Y))).continuousAt.comp
        (f := D') (hD' p hp)
    have hlt : ‖D' (p,0)‖ < C :=
      (hB p hp).trans_lt ((le_max_left B 0).trans_lt (lt_add_one _))
    exact ((hF p hp).eventually (by simp)).and (hn.eventually_lt continuousAt_const hlt)
  obtain ⟨U,hU,V,hV,hUV⟩ := Filter.mem_prod_iff.mp hGood
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp hV
  refine ⟨C,hC,ρ,hρ,fun p a => D (p,a) - D (p,0),?_⟩
  intro p hp
  have hpU : p ∈ U := mem_of_mem_nhds (mem_nhdsSet_iff_forall.mp hU p hp)
  have hGoodAt (x : X) (hx : x ∈ ball 0 ρ) : (p,x) ∈ good :=
    hUV ⟨hpU,hball hx⟩
  have hFAt (x : X) (hx : x ∈ ball 0 ρ) :
      HasFDerivAt (fun z => F (p,z)) (D (p,x)) x :=
    hasFDerivAt_jetSlot ((hGoodAt x hx).1.differentiableAt (by simp))
  have hDAt (x : X) (hx : x ∈ ball 0 ρ) :
      HasFDerivAt (fun z => D (p,z)) (jetSlotL (D' (p,x))) x :=
    hasFDerivAt_jetSlot ((hD (hGoodAt x hx).1).differentiableAt (by simp))
  have hDle (x : X) (hx : x ∈ ball 0 ρ) : ‖jetSlotL (D' (p,x))‖ ≤ C := by
    change ‖(D' (p,x)).comp (inr ℝ P X)‖ ≤ C
    calc
      _ ≤ ‖D' (p,x)‖ * ‖inr ℝ P X‖ := (D' (p,x)).opNorm_comp_le _
      _ ≤ ‖D' (p,x)‖ := mul_le_of_le_one_right (D' (p,x)).opNorm_nonneg (norm_inr_le_one _ _ _)
      _ ≤ C := (hGoodAt x hx).2.le
  have h0 : (0 : X) ∈ ball 0 ρ := mem_ball_self hρ
  have hDLip (a : X) (ha : a ∈ ball 0 ρ) (b : X) (hb : b ∈ ball 0 ρ) :
      ‖D (p,a) - D (p,b)‖ ≤ C * ‖a-b‖ :=
    (convex_ball (0 : X) ρ).norm_image_sub_le_of_norm_fderiv_le
      (fun y hy => (hDAt y hy).differentiableAt)
      (fun y hy => (hDAt y hy).fderiv.symm ▸ hDle y hy) hb ha
  have hRAt (x : X) (hx : x ∈ ball 0 ρ) :
      HasFDerivAt (R p) (D (p,x) - D (p,0)) x := by
    have h := (hFAt x hx).sub_const (F (p,0))
    simpa only [R, (hFAt 0 h0).fderiv, Pi.sub_def] using h.sub (D (p,0)).hasFDerivAt
  refine ⟨hRAt, fun a ha => ?_, fun a ha b hb => ?_⟩
  · simpa only [sub_zero] using hDLip a ha 0 h0
  · rw [sub_sub_sub_cancel_right]
    exact hDLip a ha b hb

/-- A jointly `C²` family on a neighborhood of the compact set of model
jets has a common ball and common constant for its affine Taylor remainder. -/
theorem exists_uniform_taylorRemainder_increment_bound {K : Set P} (hK : IsCompact K)
    (F : P × X → Y) (hF : ∀ p ∈ K, ContDiffAt ℝ 2 F (p,0)) :
    let R := fun p a => F (p,a) - F (p,0) - fderiv ℝ (fun x => F (p,x)) 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ K, ∀ a b : X,
      ‖a‖ < ρ → ‖b‖ < ρ → ‖R p a - R p b‖ ≤ C * max ‖a‖ ‖b‖ * ‖a-b‖ := by
  intro R
  obtain ⟨C,hC,ρ,hρ,DR,hDR⟩ := exists_uniform_taylorRemainder_hasFDerivAt_bound hK F hF
  refine ⟨C,hC,ρ,hρ,?_⟩
  intro p hp a b ha hb
  obtain ⟨hRAt,hRle,_⟩ := hDR p hp
  let M := max ‖a‖ ‖b‖
  have hM : M < ρ := max_lt ha hb
  have hsub : closedBall (0 : X) M ⊆ ball 0 ρ := closedBall_subset_ball hM
  refine (convex_closedBall (0 : X) M).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hRAt x (hsub hx)).differentiableAt) (fun x hx => ?_) ?_ ?_
  · rw [(hRAt x (hsub hx)).fderiv]
    exact (hRle x (hsub hx)).trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hC)
  · exact mem_closedBall_zero_iff.mpr (le_max_right _ _)
  · exact mem_closedBall_zero_iff.mpr (le_max_left _ _)

private theorem contDiffAt_jetCovector {e : P × X → Y} {p : P}
    (he : ContDiffAt ℝ 3 e (p,0)) :
    ContDiffAt ℝ 2 (fun z : P × X => fderiv ℝ (fun a => e (z.1,a)) z.2) (p,0) := by
  have h := (jetSlotL : ((P × X) →L[ℝ] Y) →L[ℝ] (X →L[ℝ] Y)).contDiff.contDiffAt.comp
    (p,0) (he.fderiv_right_succ (n := 2))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [he.eventually (by simp)] with z hz
  exact (hasFDerivAt_jetSlot (p := z.1) (x := z.2) (F := e) (hz.differentiableAt (by simp))).fderiv

/-- The area-covector remainder has a linearly small, Lipschitz
differential in the jet variables, uniformly over a compact parameter set. -/
theorem exists_uniform_covector_taylorRemainder_hasFDerivAt_bound {K : Set P} (hK : IsCompact K)
    (e : P × X → Y) (he : ∀ p ∈ K, ContDiffAt ℝ 3 e (p,0)) :
    let J := fun p => fderiv ℝ (fun x => e (p,x))
    let R := fun p a => J p a - J p 0 - fderiv ℝ (J p) 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∃ DR : P → X → X →L[ℝ] (X →L[ℝ] Y), ∀ p ∈ K,
        (∀ a ∈ ball 0 ρ, HasFDerivAt (R p) (DR p a) a) ∧
        (∀ a ∈ ball 0 ρ, ‖DR p a‖ ≤ C * ‖a‖) ∧
        (∀ a ∈ ball 0 ρ, ∀ b ∈ ball 0 ρ, ‖DR p a - DR p b‖ ≤ C * ‖a-b‖) :=
  exists_uniform_taylorRemainder_hasFDerivAt_bound hK
    (fun z : P × X => fderiv ℝ (fun a => e (z.1,a)) z.2)
    (fun p hp => contDiffAt_jetCovector (he p hp))

/-- The covector of a jointly `C³` density has a uniform quadratic
increment near zero, with the angular parameter ranging over a compact set. -/
theorem exists_uniform_covector_taylorIncrement_bound {K : Set P} (hK : IsCompact K)
    (e : P × X → Y) (he : ∀ p ∈ K, ContDiffAt ℝ 3 e (p,0)) :
    let J := fun p => fderiv ℝ (fun x => e (p,x))
    let R := fun p a => J p a - J p 0 - fderiv ℝ (J p) 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ p ∈ K, ∀ a b : X,
      ‖a‖ < ρ → ‖b‖ < ρ → ‖R p a - R p b‖ ≤ C * max ‖a‖ ‖b‖ * ‖a-b‖ :=
  exists_uniform_taylorRemainder_increment_bound hK
    (fun z : P × X => fderiv ℝ (fun a => e (z.1,a)) z.2)
    (fun p hp => contDiffAt_jetCovector (he p hp))

end Schauder.Analyticity
