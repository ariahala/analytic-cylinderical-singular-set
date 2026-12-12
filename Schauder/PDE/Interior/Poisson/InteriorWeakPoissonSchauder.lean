import Schauder.PDE.Interior.Poisson.InteriorWeakPoissonFirstGradient
import Schauder.PDE.Interior.Poisson.InteriorPoissonClassicalGradientUpgrade
import Schauder.PDE.Interior.Poisson.InteriorPoissonAffineLocalization
import Mathlib.MeasureTheory.Measure.OpenPos

namespace Schauder

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

private def poissonChart {d : ℕ} (b c : Vec d) (r : ℝ) (x : Vec d) : Vec d :=
  c + r • (x - b)

private theorem poissonChart_dist {d : ℕ} (b c : Vec d) {r : ℝ} (hr : 0 ≤ r)
    (x y : Vec d) :
    dist (poissonChart b c r x) (poissonChart b c r y) = r * dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  have h : poissonChart b c r x - poissonChart b c r y = r • (x - y) := by
    unfold poissonChart
    calc
      c + r • (x - b) - (c + r • (y - b)) = r • (x - b) - r • (y - b) := by
        abel
      _ = r • (x - y) := by
        rw [← smul_sub]
        congr 1
        abel
  rw [h, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]

private theorem poissonChart_preimage_ball {d : ℕ} (b c : Vec d) {r : ℝ}
    (hr : 0 < r) (R : ℝ) :
    poissonChart b c r ⁻¹' Metric.ball c (r * R) = Metric.ball b R := by
  ext x
  simp only [mem_preimage, Metric.mem_ball]
  have hb : poissonChart b c r b = c := by
    simp only [poissonChart, sub_self, smul_zero, add_zero]
  have hd : dist (poissonChart b c r x) c = r * dist x b :=
    (congrArg (dist (poissonChart b c r x)) hb.symm).trans
      (poissonChart_dist b c hr.le x b)
  rw [hd]
  constructor
  · intro h
    exact lt_of_not_ge fun hge => (not_lt_of_ge (mul_le_mul_of_nonneg_left hge hr.le)) h
  · intro h
    exact mul_lt_mul_of_pos_left h hr

private theorem poissonChart_contDiff {d : ℕ} (b c : Vec d) (r : ℝ)
    {k : ℕ∞} : ContDiff ℝ k (poissonChart b c r) := by
  unfold poissonChart
  fun_prop

private theorem poissonChart_integral {d : ℕ} (b c : Vec d) (r : ℝ)
    (f : Vec d → ℝ) :
    (∫ x, f (poissonChart b c r x) ∂volume) =
      |(r ^ Module.finrank ℝ (Vec d))⁻¹| • (∫ x, f x ∂volume) := by
  have heq (x : Vec d) : poissonChart b c r x = r • x + (c - r • b) := by
    unfold poissonChart
    rw [smul_sub]
    abel
  simp_rw [heq]
  let g (x : Vec d) := f (x + (c - r • b))
  have hg : (∫ x, g x ∂volume) = ∫ x, f x ∂volume := by
    dsimp only [g]
    first
    | exact integral_add_right_eq_self (μ := volume) f (c - r • b)
    | exact integral_add_right_eq_self f (c - r • b)
    | apply integral_add_right_eq_self
  change (∫ x, g (r • x) ∂volume) = _
  rw [← hg]
  first
  | exact integral_comp_smul (μ := volume) g r
  | exact Measure.integral_comp_smul (μ := volume) g r
  | apply integral_comp_smul
  | apply Measure.integral_comp_smul

/-- Pull back restricted almost-everywhere statements without assuming that the
functions in the statement are measurable. -/
private theorem poissonChart_ae {d : ℕ} (b c : Vec d) {r : ℝ}
    (hr : 0 < r) (R : ℝ) {p : Vec d → Prop}
    (hp : ∀ᵐ x ∂volume.restrict (Metric.ball c (r * R)), p x) :
    ∀ᵐ x ∂volume.restrict (Metric.ball b R), p (poissonChart b c r x) := by
  let t := Metric.ball c (r * R)
  let s := Metric.ball b R
  let A : Set (Vec d) := {x | ¬ p x}
  have ht : MeasurableSet t := Metric.isOpen_ball.measurableSet
  have hs : MeasurableSet s := Metric.isOpen_ball.measurableSet
  have hA : volume (A ∩ t) = 0 := by
    have h : (volume.restrict t) A = 0 := ae_iff.mp hp
    rwa [Measure.restrict_apply' ht] at h
  obtain ⟨K, hAK, hKm, hK₀⟩ := exists_measurable_superset_of_null hA
  let L := K ∩ t
  let P := poissonChart b c r ⁻¹' L
  have hLm : MeasurableSet L := hKm.inter ht
  have hPm : MeasurableSet P :=
    hLm.preimage (poissonChart_contDiff b c r (k := 0)).continuous.measurable
  have hL₀ : volume L = 0 := le_antisymm
    ((measure_mono inter_subset_left).trans_eq hK₀) zero_le
  have hPs : P ⊆ s := by
    intro x hx
    have hxt : poissonChart b c r x ∈ t := hx.2
    change x ∈ Metric.ball b R
    rw [← poissonChart_preimage_ball b c hr R]
    exact hxt
  have hPfin : volume P ≠ ⊤ := ne_of_lt (calc
    volume P ≤ volume (Metric.closedBall b R) :=
      measure_mono (hPs.trans Metric.ball_subset_closedBall)
    _ < ⊤ := (isCompact_closedBall b R).measure_lt_top)
  have hfun : (fun x => L.indicator (fun _ => (1 : ℝ)) (poissonChart b c r x)) =
      P.indicator (fun _ => (1 : ℝ)) := by
    funext x
    by_cases hx : poissonChart b c r x ∈ L
    · rw [indicator_of_mem hx, indicator_of_mem (show x ∈ P from hx)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (show x ∉ P from hx)]
  have hi := poissonChart_integral b c r (L.indicator (fun _ => (1 : ℝ)))
  rw [hfun, integral_indicator hPm, integral_indicator hLm] at hi
  have hreal : (volume P).toReal = 0 := by
    simpa [setIntegral_const, Measure.real, hL₀] using hi
  have hP₀ : volume P = 0 := by
    have h := congrArg ENNReal.ofReal hreal
    simpa only [ENNReal.ofReal_toReal hPfin, ENNReal.ofReal_zero] using h
  apply ae_iff.mpr
  rw [Measure.restrict_apply' hs]
  refine le_antisymm ((measure_mono ?_).trans_eq hP₀) zero_le
  intro x hx
  have hxt : poissonChart b c r x ∈ t := by
    have hxs : x ∈ Metric.ball b R := hx.2
    change x ∈ poissonChart b c r ⁻¹' Metric.ball c (r * R)
    rw [poissonChart_preimage_ball b c hr R]
    exact hxs
  exact ⟨hAK ⟨hx.1, hxt⟩, hxt⟩

private theorem poisson_holder_iff_dist {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {K α : ℝ≥0} {f : X → Y} {s : Set X} :
    HolderOnWith K α f s ↔
      ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
  have hconvert (x y : X) :
      (edist (f x) (f y) ≤ (K : ENNReal) * edist x y ^ (α : ℝ)) ↔
        dist (f x) (f y) ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
    have hp : ((nndist x y ^ (α : ℝ) : ℝ≥0) : ENNReal) =
        (nndist x y : ENNReal) ^ (α : ℝ) := by
      first
      | exact ENNReal.coe_rpow_of_nonneg α.coe_nonneg
      | exact ENNReal.coe_rpow_of_nonneg (nndist x y) α.coe_nonneg
    rw [edist_nndist, edist_nndist, ← hp, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.symm
  constructor
  · intro h x hx y hy
    exact (hconvert x y).mp (h x hx y hy)
  · intro h x hx y hy
    exact (hconvert x y).mpr (h x hx y hy)

private theorem poisson_half_forcing {d m : ℕ} (a : Vec d) (F : Vec d → Vec m)
    (N H α : ℝ≥0) (hball : Metric.ball a (1 / 2) ⊆ Metric.ball 0 1)
    (hN : ∀ x ∈ Metric.ball 0 1, ‖F x‖ ≤ (N : ℝ))
    (hH : HolderOnWith H α F (Metric.ball 0 1)) :
    let G (x : Vec d) := ((1 / 2 : ℝ) ^ 2) • F (poissonChart 0 a (1 / 2) x)
    (∀ x ∈ Metric.ball 0 1, ‖G x‖ ≤ (N : ℝ)) ∧
      HolderOnWith H α G (Metric.ball 0 1) := by
  intro G
  have hmap (x : Vec d) (hx : x ∈ Metric.ball 0 1) :
      poissonChart 0 a (1 / 2) x ∈ Metric.ball 0 1 := by
    apply hball
    have hpre : poissonChart 0 a (1 / 2) ⁻¹' Metric.ball a (1 / 2) =
        Metric.ball 0 1 := by
      simpa only [mul_one] using
        poissonChart_preimage_ball 0 a (show (0 : ℝ) < 1 / 2 by norm_num) 1
    change x ∈ poissonChart 0 a (1 / 2) ⁻¹' Metric.ball a (1 / 2)
    rwa [hpre]
  constructor
  · intro x hx
    change ‖((1 / 2 : ℝ) ^ 2) • F (poissonChart 0 a (1 / 2) x)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc
      _ ≤ (1 / 2 : ℝ) ^ 2 * N := mul_le_mul_of_nonneg_left (hN _ (hmap x hx)) (by positivity)
      _ ≤ N := by nlinarith [N.coe_nonneg]
  · apply poisson_holder_iff_dist.mpr
    intro x hx y hy
    have hxy := poisson_holder_iff_dist.mp hH _ (hmap x hx) _ (hmap y hy)
    have hpow : dist (poissonChart 0 a (1 / 2) x) (poissonChart 0 a (1 / 2) y) ^
        (α : ℝ) ≤ dist x y ^ (α : ℝ) := by
      apply Real.rpow_le_rpow dist_nonneg _ α.coe_nonneg
      rw [poissonChart_dist 0 a (by norm_num)]
      exact mul_le_of_le_one_left dist_nonneg (by norm_num)
    change dist (((1 / 2 : ℝ) ^ 2) • F (poissonChart 0 a (1 / 2) x))
      (((1 / 2 : ℝ) ^ 2) • F (poissonChart 0 a (1 / 2) y)) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), ← dist_eq_norm]
    calc
      _ ≤ dist (F (poissonChart 0 a (1 / 2) x)) (F (poissonChart 0 a (1 / 2) y)) :=
        mul_le_of_le_one_left dist_nonneg (by norm_num)
      _ ≤ _ := hxy.trans (mul_le_mul_of_nonneg_left hpow H.coe_nonneg)

private theorem poissonChart_fderiv {d m : ℕ} (b c : Vec d) (r : ℝ)
    {f : Vec d → Vec m} {x : Vec d} (hf : DifferentiableAt ℝ f (poissonChart b c r x)) :
    fderiv ℝ (f ∘ poissonChart b c r) x = r • fderiv ℝ f (poissonChart b c r x) := by
  have hA : HasFDerivAt (poissonChart b c r)
      (r • ContinuousLinearMap.id ℝ (Vec d)) x :=
    (((hasFDerivAt_id x).sub_const b).const_smul r).const_add c
  rw [(hf.hasFDerivAt.comp x hA).fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change fderiv ℝ f _ (r • v) = r • fderiv ℝ f _ v
  exact map_smul _ _ _

private theorem poissonChart_second {d m : ℕ} (b c : Vec d) (r : ℝ)
    {f : Vec d → Vec m} {s : Set (Vec d)} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) {x : Vec d} (hx : poissonChart b c r x ∈ s) :
    fderiv ℝ (fderiv ℝ (f ∘ poissonChart b c r)) x =
      (r * r) • fderiv ℝ (fderiv ℝ f) (poissonChart b c r x) := by
  have h₁ : ContDiffOn ℝ 1 (fderiv ℝ f) s :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp
      (show ContDiffOn ℝ (1 + 1) f s by simpa only [one_add_one_eq_two] using hf)).2.2
  have hpre : IsOpen (poissonChart b c r ⁻¹' s) :=
    hs.preimage (poissonChart_contDiff b c r (k := 0)).continuous
  have heq : fderiv ℝ (f ∘ poissonChart b c r) =ᶠ[𝓝 x]
      fun y => r • fderiv ℝ f (poissonChart b c r y) := by
    filter_upwards [hpre.mem_nhds (show x ∈ poissonChart b c r ⁻¹' s from hx)] with y hy
    exact poissonChart_fderiv b c r
      ((hf.differentiableOn (by norm_num) _ hy).differentiableAt (hs.mem_nhds hy))
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) (poissonChart b c r x) :=
    (h₁.differentiableOn one_ne_zero _ hx).differentiableAt (hs.mem_nhds hx)
  have hA : HasFDerivAt (poissonChart b c r)
      (r • ContinuousLinearMap.id ℝ (Vec d)) x :=
    (((hasFDerivAt_id x).sub_const b).const_smul r).const_add c
  have hderiv : HasFDerivAt (fun y => r • fderiv ℝ f (poissonChart b c r y))
      (r • ((fderiv ℝ (fderiv ℝ f) (poissonChart b c r x)).comp
        (r • ContinuousLinearMap.id ℝ (Vec d)))) x :=
    (hdiff.hasFDerivAt.comp x hA).const_smul r
  rw [heq.fderiv_eq, hderiv.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change r • (fderiv ℝ (fderiv ℝ f) _ (r • v)) = (r * r) • fderiv ℝ (fderiv ℝ f) _ v
  rw [map_smul, smul_smul]

private theorem poisson_hessian_smul_norm_le {d m : ℕ}
    (r : ℝ) (hr : 0 ≤ r) (L : Vec d →L[ℝ] (Vec d →L[ℝ] Vec m)) :
    ‖r • L‖ ≤ r * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (r • L) (mul_nonneg hr (norm_nonneg L)) ?_
  intro v
  refine ContinuousLinearMap.opNorm_le_bound ((r • L) v)
    (mul_nonneg (mul_nonneg hr (norm_nonneg L)) (norm_nonneg v)) ?_
  intro w
  rw [ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hr]
  calc
    r * ‖L v w‖ ≤ r * (‖L v‖ * ‖w‖) :=
      mul_le_mul_of_nonneg_left ((L v).le_opNorm w) hr
    _ ≤ r * ((‖L‖ * ‖v‖) * ‖w‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg w)) hr
    _ = (r * ‖L‖ * ‖v‖) * ‖w‖ := by rw [← mul_assoc, ← mul_assoc]

/-- Interior Poisson regularity for bounded weak solutions, with a constant
independent of the Euclidean target dimension. -/
theorem interior_schauder_weak_poisson
    (d : ℕ) (α : ℝ≥0) (hd : 1 ≤ d) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (u F : Vec d → Vec m) (M N H : ℝ≥0),
      let B₁ : Set (Vec d) := Metric.ball 0 1
      let Bhalf : Set (Vec d) := Metric.ball 0 (1 / 2)
      AEStronglyMeasurable u (volume.restrict B₁) →
      (∀ᵐ x ∂volume.restrict B₁, ‖u x‖ ≤ (M : ℝ)) →
      (∀ x ∈ B₁, ‖F x‖ ≤ (N : ℝ)) →
      HolderOnWith H α F B₁ →
      (∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B₁ →
        let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
        (∫ x in B₁, (∑ i : Fin d,
          fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
          ∫ x in B₁, φ x • F x) →
      ∃ U : Vec d → Vec m,
        U =ᵐ[volume.restrict Bhalf] u ∧ ContDiffOn ℝ 2 U Bhalf ∧
          (∀ x ∈ Bhalf, ‖fderiv ℝ U x‖ ≤ (↑(C * (M + N + H)) : ℝ)) ∧
          (∀ x ∈ Bhalf, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ (↑(C * (M + N + H)) : ℝ)) ∧
          HolderOnWith (C * (M + N + H)) α (fderiv ℝ (fderiv ℝ U)) Bhalf := by
  obtain ⟨Cg, hg⟩ := interior_weak_poisson_first_gradient d α hd hα hα₁
  obtain ⟨Ch, hh⟩ := interior_poisson_schauder_of_c1_weak_solution d α hα hα₁
  let D : ℝ≥0 := Ch * (Cg + 1)
  let C : ℝ≥0 := Cg + 256 * D
  refine ⟨C, ?_⟩
  intro m u F M N H B₁ Bhalf hu hM hN hH htest
  let Q : ℝ≥0 := M + N + H
  let A : ℝ≥0 := D * Q
  obtain ⟨U, hUu, hU₁, hUg, _⟩ := hg m u F M N H hu hM hN hH htest
  let J := fderiv ℝ (fderiv ℝ U)
  have hlocal (a : Vec d) (ha : a ∈ Bhalf) :
      let E := Bhalf ∩ Metric.ball a (1 / 8)
      ContDiffOn ℝ 2 U E ∧
        (∀ x ∈ E, ‖J x‖ ≤ 16 * (A : ℝ)) ∧
        (∀ x ∈ E, ∀ y ∈ E, dist (J x) (J y) ≤
          64 * (A : ℝ) * dist x y ^ (α : ℝ)) := by
    let E := Bhalf ∩ Metric.ball a (1 / 8)
    change ContDiffOn ℝ 2 U E ∧ (∀ x ∈ E, ‖J x‖ ≤ 16 * (A : ℝ)) ∧ _
    have hE : IsOpen E := Metric.isOpen_ball.inter Metric.isOpen_ball
    have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
    have hball : Metric.ball a (1 / 2) ⊆ B₁ := by
      intro x hx
      exact Metric.mem_ball.mpr (calc
        dist x 0 ≤ dist x a + dist a 0 := dist_triangle _ _ _
        _ < 1 := by linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp ha])
    have hball₀ : Metric.ball (0 : Vec d) (1 / 2) ⊆ B₁ :=
      Metric.ball_subset_ball (by norm_num)
    let S := poissonChart (0 : Vec d) a (1 / 2)
    let T := poissonChart (0 : Vec d) 0 (1 / 2)
    let R := poissonChart a (0 : Vec d) 4
    let u₁ := u ∘ S
    let F₁ := fun x => ((1 / 2 : ℝ) ^ 2) • F (S x)
    have hS (x : Vec d) : S x = a + (1 / 2 : ℝ) • x := by
      simp [S, poissonChart]
    have hT (x : Vec d) : T x = (1 / 2 : ℝ) • x := by
      simp [T, poissonChart]
    have hTR (x : Vec d) : S (T (R x)) = x := by
      rw [hS, hT]
      change a + (1 / 2 : ℝ) • ((1 / 2 : ℝ) • (0 + (4 : ℝ) • (x - a))) = x
      rw [zero_add, smul_smul, smul_smul, show (1 / 2 : ℝ) * (1 / 2) * 4 = 1 by norm_num,
        one_smul]
      abel
    have hRball : R ⁻¹' Bhalf = Metric.ball a (1 / 8) := by
      simpa only [show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num] using
        poissonChart_preimage_ball a (0 : Vec d) (show (0 : ℝ) < 4 by norm_num) (1 / 8)
    have hmono : volume.restrict (Metric.ball a (1 / 2)) ≤ volume.restrict B₁ :=
      Measure.restrict_mono hball le_rfl
    have hpull {p : Vec d → Prop}
        (hp : ∀ᵐ x ∂volume.restrict B₁, p x) :
        ∀ᵐ x ∂volume.restrict B₁, p (S x) := by
      apply poissonChart_ae (0 : Vec d) a hhalf 1
      simpa only [mul_one] using hp.filter_mono (ae_mono hmono)
    have hu₁ : AEStronglyMeasurable u₁ (volume.restrict B₁) := by
      have hm : StronglyMeasurable (hu.mk u ∘ S) :=
        hu.stronglyMeasurable_mk.comp_measurable
          (poissonChart_contDiff 0 a (1 / 2) (k := 0)).continuous.measurable
      have heq : u₁ =ᵐ[volume.restrict B₁] (hu.mk u ∘ S) :=
        hpull (p := fun x => u x = hu.mk u x) hu.ae_eq_mk
      exact hm.aestronglyMeasurable.congr heq.symm
    have hM₁ : ∀ᵐ x ∂volume.restrict B₁, ‖u₁ x‖ ≤ (M : ℝ) := hpull hM
    obtain ⟨hN₁, hH₁⟩ := poisson_half_forcing a F N H α hball hN hH
    have htest₁ := weakPoisson_unitBall_affine_pullback u F a (1 / 2) hhalf hball htest
    obtain ⟨w, hwu, hw₁, hwg, _⟩ :=
      hg m u₁ F₁ M N H hu₁ hM₁ hN₁ hH₁
        (by simpa only [u₁, Function.comp_apply, F₁, hS] using htest₁)

    let W := w ∘ T
    let F₂ := fun x => ((1 / 2 : ℝ) ^ 2) • F₁ (T x)
    have hTpre : T ⁻¹' Bhalf = B₁ := by
      simpa only [mul_one] using
        poissonChart_preimage_ball (0 : Vec d) 0 hhalf 1
    have hTball : MapsTo T B₁ Bhalf := by
      intro x hx
      change x ∈ T ⁻¹' Bhalf
      rwa [hTpre]
    have hW₁ : ContDiffOn ℝ 1 W B₁ :=
      hw₁.comp (poissonChart_contDiff 0 0 (1 / 2)).contDiffOn hTball
    have hWg (x : Vec d) (hx : x ∈ B₁) : ‖fderiv ℝ W x‖ ≤ (↑(Cg * Q) : ℝ) := by
      have hdx := (hw₁.differentiableOn one_ne_zero _ (hTball hx)).differentiableAt
        (Metric.isOpen_ball.mem_nhds (hTball hx))
      rw [show fderiv ℝ W x = (1 / 2 : ℝ) • fderiv ℝ w (T x) from
        poissonChart_fderiv 0 0 (1 / 2) hdx, norm_smul, Real.norm_eq_abs,
        abs_of_pos hhalf]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hwg _ (hTball hx))
    have hWeq : W =ᵐ[volume.restrict B₁] (u₁ ∘ T) := by
      have hp : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec d) ((1 / 2) * 1)),
          w y = u₁ y := by
        rw [mul_one]
        exact hwu
      exact poissonChart_ae (0 : Vec d) 0 hhalf 1
        (p := fun y => w y = u₁ y) hp
    obtain ⟨hN₂, hH₂⟩ := poisson_half_forcing (0 : Vec d) F₁ N H α hball₀ hN₁ hH₁
    have htest₂ := weakPoisson_unitBall_affine_pullback u₁ F₁ 0 (1 / 2)
      hhalf hball₀ (by simpa only [u₁, Function.comp_apply, F₁, hS] using htest₁)
    have htestW :
        ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B₁ →
          let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
          (∫ x in B₁, (∑ i : Fin d,
            fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • W x) =
            ∫ x in B₁, φ x • F₂ x := by
      intro φ hφ hφc hφB
      let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
      let lap (x : Vec d) : ℝ :=
        ∑ i : Fin d, fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)
      change (∫ x in B₁, lap x • W x) = ∫ x in B₁, φ x • F₂ x
      calc
        (∫ x in B₁, lap x • W x) = ∫ x in B₁, lap x • (u₁ ∘ T) x := by
          apply integral_congr_ae
          filter_upwards [hWeq] with x hx
          rw [hx]
        _ = ∫ x in B₁, φ x • F₂ x := by
          simpa only [lap, e, F₂, Function.comp_apply, hT, zero_add] using
            htest₂ φ hφ hφc hφB
    obtain ⟨hW₂, hWh, hWH⟩ := hh m W F₂ (Cg * Q) N H hW₁ hWg hN₂ hH₂ htestW
    have hcoef : Ch * (Cg * Q + N + H) ≤ A := by
      change Ch * (Cg * Q + N + H) ≤ (Ch * (Cg + 1)) * Q
      rw [mul_assoc, add_mul, one_mul]
      apply mul_le_mul_of_nonneg_left _ zero_le
      have hNH : N + H ≤ Q := by
        dsimp only [Q]
        rw [add_assoc]
        exact le_add_of_nonneg_left zero_le
      calc
        Cg * Q + N + H = Cg * Q + (N + H) := add_assoc _ _ _
        _ ≤ Cg * Q + Q := add_le_add le_rfl hNH
    have hWh' (x : Vec d) (hx : x ∈ Bhalf) :
        ‖fderiv ℝ (fderiv ℝ W) x‖ ≤ (A : ℝ) :=
      (hWh x hx).trans (NNReal.coe_le_coe.mpr hcoef)
    have hWH' (x : Vec d) (hx : x ∈ Bhalf) (y : Vec d) (hy : y ∈ Bhalf) :
        dist (fderiv ℝ (fderiv ℝ W) x) (fderiv ℝ (fderiv ℝ W) y) ≤
          (A : ℝ) * dist x y ^ (α : ℝ) :=
      (poisson_holder_iff_dist.mp hWH x hx y hy).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hcoef) (by positivity))

    let V := W ∘ R
    have hRE : MapsTo R E Bhalf := by
      intro x hx
      change x ∈ R ⁻¹' Bhalf
      rw [hRball]
      exact hx.2
    have hV₂ : ContDiffOn ℝ 2 V E :=
      hW₂.comp (poissonChart_contDiff a 0 4).contDiffOn hRE
    have hWeq' : W =ᵐ[volume.restrict Bhalf] (u₁ ∘ T) :=
      hWeq.filter_mono (ae_mono (Measure.restrict_mono hball₀ le_rfl))
    have hVu : V =ᵐ[volume.restrict (Metric.ball a (1 / 8))] u := by
      have hp : ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec d) (4 * (1 / 8))),
          W y = (u₁ ∘ T) y := by
        rw [show (4 : ℝ) * (1 / 8) = 1 / 2 by norm_num]
        exact hWeq'
      filter_upwards [poissonChart_ae a (0 : Vec d) (by norm_num : (0 : ℝ) < 4)
        (1 / 8) (p := fun y => W y = (u₁ ∘ T) y) hp] with x hx
      exact hx.trans (congrArg u (hTR x))
    have hUVae : U =ᵐ[volume.restrict E] V :=
      (hUu.filter_mono (ae_mono (Measure.restrict_mono inter_subset_left le_rfl))).trans
        ((hVu.filter_mono (ae_mono (Measure.restrict_mono inter_subset_right le_rfl))).symm)
    have hEclosure : E ⊆ closure (interior E) := by
      rw [hE.interior_eq]
      exact subset_closure
    have hUV : EqOn U V E := by
      have hUc : ContinuousOn U E := hU₁.continuousOn.mono inter_subset_left
      exact eqOn_of_ae_eq hUVae hUc hV₂.continuousOn hEclosure
    have hJet (x : Vec d) (hx : x ∈ E) :
        J x = (16 : ℝ) • fderiv ℝ (fderiv ℝ W) (R x) := by
      have hfirst : fderiv ℝ U =ᶠ[𝓝 x] fderiv ℝ V := by
        filter_upwards [hE.mem_nhds hx] with y hy
        have hEq : U =ᶠ[𝓝 y] V := by
          filter_upwards [hE.mem_nhds hy] with z hz
          exact hUV hz
        exact hEq.fderiv_eq
      change fderiv ℝ (fderiv ℝ U) x = _
      rw [hfirst.fderiv_eq]
      simpa only [show (4 : ℝ) * 4 = 16 by norm_num] using
        poissonChart_second a (0 : Vec d) 4 Metric.isOpen_ball hW₂ (hRE hx)
    refine ⟨hV₂.congr (fun _ hx => hUV hx), ?_, ?_⟩
    · intro x hx
      rw [hJet x hx]
      exact (poisson_hessian_smul_norm_le 16 (by norm_num) _).trans
        (mul_le_mul_of_nonneg_left (hWh' _ (hRE hx)) (by norm_num))
    · intro x hx y hy
      let Lx := fderiv ℝ (fderiv ℝ W) (R x)
      let Ly := fderiv ℝ (fderiv ℝ W) (R y)
      have hscale : dist (J x) (J y) ≤ 16 * dist Lx Ly := by
        rw [hJet x hx, hJet y hy]
        change dist ((16 : ℝ) • Lx) ((16 : ℝ) • Ly) ≤ 16 * dist Lx Ly
        calc
          dist ((16 : ℝ) • Lx) ((16 : ℝ) • Ly) =
              ‖(16 : ℝ) • Lx - (16 : ℝ) • Ly‖ :=
            dist_eq_norm ((16 : ℝ) • Lx) ((16 : ℝ) • Ly)
          _ = ‖(16 : ℝ) • (Lx - Ly)‖ :=
            congrArg (fun T : Vec d →L[ℝ] (Vec d →L[ℝ] Vec m) => ‖T‖)
              (smul_sub (16 : ℝ) Lx Ly).symm
          _ ≤ 16 * ‖Lx - Ly‖ := poisson_hessian_smul_norm_le 16 (by norm_num) _
          _ = 16 * dist Lx Ly := congrArg (fun t : ℝ => 16 * t) (dist_eq_norm Lx Ly).symm
      have hp : dist (R x) (R y) ^ (α : ℝ) ≤ 4 * dist x y ^ (α : ℝ) := by
        rw [poissonChart_dist a 0 (by norm_num : (0 : ℝ) ≤ 4),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) dist_nonneg]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc
          (4 : ℝ) ^ (α : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (NNReal.coe_le_coe.mpr hα₁.le)
          _ = 4 := Real.rpow_one _
      calc
        dist (J x) (J y) ≤ 16 * dist Lx Ly := hscale
        _ ≤ 16 * ((A : ℝ) * dist (R x) (R y) ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left (hWH' _ (hRE hx) _ (hRE hy)) (by norm_num)
        _ ≤ 16 * ((A : ℝ) * (4 * dist x y ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp A.coe_nonneg) (by norm_num)
        _ = _ := by ring

  have hcenter (a : Vec d) (ha : a ∈ Bhalf) :
      a ∈ Bhalf ∩ Metric.ball a (1 / 8) :=
    ⟨ha, Metric.mem_ball_self (by norm_num)⟩
  have hU₂ : ContDiffOn ℝ 2 U Bhalf := by
    intro a ha
    have hopen : IsOpen (Bhalf ∩ Metric.ball a (1 / 8)) :=
      Metric.isOpen_ball.inter Metric.isOpen_ball
    exact ((hlocal a ha).1.contDiffAt (hopen.mem_nhds (hcenter a ha))).contDiffWithinAt
  have hsup (x : Vec d) (hx : x ∈ Bhalf) : ‖J x‖ ≤ 16 * (A : ℝ) :=
    (hlocal x hx).2.1 x (hcenter x hx)
  have hC : 256 * (A : ℝ) ≤ (↑(C * Q) : ℝ) := by
    simp only [C, A, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_ofNat]
    nlinarith [mul_nonneg Cg.coe_nonneg Q.coe_nonneg]
  refine ⟨U, hUu, hU₂, ?_, ?_, poisson_holder_iff_dist.mpr ?_⟩
  · intro x hx
    exact (hUg x hx).trans (NNReal.coe_le_coe.mpr
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le) zero_le))
  · intro x hx
    exact (hsup x hx).trans ((by nlinarith [A.coe_nonneg] :
      16 * (A : ℝ) ≤ 256 * (A : ℝ)).trans hC)
  · intro x hx y hy
    change dist (J x) (J y) ≤ (↑(C * Q) : ℝ) * dist x y ^ (α : ℝ)
    have hp₀ : 0 ≤ dist x y ^ (α : ℝ) := by positivity
    by_cases hxy : dist x y < 1 / 8
    · have hy' : y ∈ Metric.ball x (1 / 8) := by
        apply Metric.mem_ball.mpr
        rwa [dist_comm]
      exact ((hlocal x hx).2.2 x (hcenter x hx) y ⟨hy, hy'⟩).trans
        (mul_le_mul_of_nonneg_right
          ((by nlinarith [A.coe_nonneg] : 64 * (A : ℝ) ≤ 256 * (A : ℝ)).trans hC) hp₀)
    · have hpow : 1 ≤ 8 * dist x y ^ (α : ℝ) := by
        have hbase : 1 ≤ (8 : ℝ) * dist x y := by linarith [le_of_not_gt hxy]
        have h₁ : 1 ≤ ((8 : ℝ) * dist x y) ^ (α : ℝ) := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hbase α.coe_nonneg
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 8) dist_nonneg] at h₁
        refine h₁.trans (mul_le_mul_of_nonneg_right ?_ hp₀)
        calc
          (8 : ℝ) ^ (α : ℝ) ≤ (8 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (NNReal.coe_le_coe.mpr hα₁.le)
          _ = 8 := Real.rpow_one _
      calc
        dist (J x) (J y) = ‖J x - J y‖ := dist_eq_norm (J x) (J y)
        _ ≤ ‖J x‖ + ‖J y‖ := norm_sub_le (J x) (J y)
        _ ≤ 16 * (A : ℝ) + 16 * (A : ℝ) := add_le_add (hsup x hx) (hsup y hy)
        _ = 32 * (A : ℝ) := by ring
        _ ≤ (32 * (A : ℝ)) * (8 * dist x y ^ (α : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hpow
        _ = (256 * (A : ℝ)) * dist x y ^ (α : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hC hp₀

/-- A vector-valued `C¹` weak Poisson solution on the ball of radius `3/4`
is `C²` on the ball of radius `23/32`. Its interior Hessian norm and
Hölder seminorm have a bound independent of the target dimension. -/
theorem interior_poisson_schauder_of_c1_ball_three_quarters
    (d : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (u F : Vec d → Vec m) (M N H : ℝ≥0),
      let B : Set (Vec d) := Metric.ball 0 (3 / 4)
      let B' : Set (Vec d) := Metric.ball 0 (23 / 32)
      let e : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
      let J := fderiv ℝ (fderiv ℝ u)
      ContDiffOn ℝ 1 u B →
      (∀ x ∈ B, ‖fderiv ℝ u x‖ ≤ (M : ℝ)) →
      (∀ x ∈ B, ‖F x‖ ≤ (N : ℝ)) →
      HolderOnWith H α F B →
      (∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        (∫ x in B, (∑ i : Fin d,
          fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
          ∫ x in B, φ x • F x) →
      ContDiffOn ℝ 2 u B' ∧
        (∀ x ∈ B', ‖J x‖ ≤ (↑(C * (M + N + H)) : ℝ)) ∧
        HolderOnWith (C * (M + N + H)) α J B' := by
  obtain ⟨Ch, hh⟩ := interior_poisson_schauder_of_c1_weak_solution d α hα hα₁
  refine ⟨131072 * Ch, ?_⟩
  intro m u F M N H B B' e J hu hM hN hH hweak
  let Q : ℝ≥0 := M + N + H
  let A : ℝ≥0 := Ch * Q
  let U : Set (Vec d) := Metric.ball 0 1
  let U' : Set (Vec d) := Metric.ball 0 (1 / 2)
  have hBopen : IsOpen B := Metric.isOpen_ball
  have hαpow {s : ℝ} (hs : 1 ≤ s) : s ^ (α : ℝ) ≤ s := by
    calc
      s ^ (α : ℝ) ≤ s ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hs (NNReal.coe_le_coe.mpr hα₁.le)
      _ = s := Real.rpow_one _
  have hlocal (a : Vec d) (ha : a ∈ B') :
      let E := Metric.ball a (1 / 64)
      ContDiffOn ℝ 2 u E ∧
        (∀ x ∈ E, ‖J x‖ ≤ 1024 * (A : ℝ)) ∧
        (∀ x ∈ E, ∀ y ∈ E, dist (J x) (J y) ≤
          32768 * (A : ℝ) * dist x y ^ (α : ℝ)) := by
    let E : Set (Vec d) := Metric.ball a (1 / 64)
    change ContDiffOn ℝ 2 u E ∧ (∀ x ∈ E, ‖J x‖ ≤ 1024 * (A : ℝ)) ∧ _
    have hρ : (0 : ℝ) < 1 / 32 := by norm_num
    have hball : Metric.ball a (1 / 32) ⊆ B := by
      intro x hx
      exact Metric.mem_ball.mpr (calc
        dist x 0 ≤ dist x a + dist a 0 := dist_triangle _ _ _
        _ < 3 / 4 := by linarith [Metric.mem_ball.mp hx, Metric.mem_ball.mp ha])
    let S := poissonChart (0 : Vec d) a (1 / 32)
    let R := poissonChart a (0 : Vec d) 32
    have hS (x : Vec d) : S x = a + (1 / 32 : ℝ) • x := by
      simp [S, poissonChart]
    have hSR (x : Vec d) : S (R x) = x := by
      rw [hS]
      change a + (1 / 32 : ℝ) • (0 + (32 : ℝ) • (x - a)) = x
      rw [zero_add, smul_smul, show (1 / 32 : ℝ) * 32 = 1 by norm_num, one_smul]
      abel
    have hSM : MapsTo S U B := by
      intro x hx
      apply hball
      change x ∈ S ⁻¹' Metric.ball a (1 / 32)
      rw [show S ⁻¹' Metric.ball a (1 / 32) = U from
        by simpa only [mul_one] using poissonChart_preimage_ball (0 : Vec d) a hρ 1]
      exact hx
    have hRM : MapsTo R E U' := by
      intro x hx
      change x ∈ R ⁻¹' Metric.ball (0 : Vec d) (1 / 2)
      rw [show R ⁻¹' Metric.ball (0 : Vec d) (1 / 2) = E from
        by simpa only [show (32 : ℝ) * (1 / 64) = 1 / 2 by norm_num] using
          poissonChart_preimage_ball a (0 : Vec d) (by norm_num : (0 : ℝ) < 32) (1 / 64)]
      exact hx
    let W := u ∘ S
    let F' := fun x => ((1 / 32 : ℝ) ^ 2) • F (S x)
    have hW : ContDiffOn ℝ 1 W U :=
      hu.comp (poissonChart_contDiff 0 a (1 / 32)).contDiffOn hSM
    have hWM (x : Vec d) (hx : x ∈ U) : ‖fderiv ℝ W x‖ ≤ (M : ℝ) := by
      have hdx := ((hu.differentiableOn one_ne_zero) _ (hSM hx)).differentiableAt
        (hBopen.mem_nhds (hSM hx))
      rw [show fderiv ℝ W x = (1 / 32 : ℝ) • fderiv ℝ u (S x) from
        poissonChart_fderiv 0 a (1 / 32) hdx, norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hM _ (hSM hx))
    have hN' (x : Vec d) (hx : x ∈ U) : ‖F' x‖ ≤ (N : ℝ) := by
      change ‖((1 / 32 : ℝ) ^ 2) • F (S x)‖ ≤ (N : ℝ)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hN _ (hSM hx))
    have hH' : HolderOnWith H α F' U := by
      apply poisson_holder_iff_dist.mpr
      intro x hx y hy
      change dist (((1 / 32 : ℝ) ^ 2) • F (S x)) (((1 / 32 : ℝ) ^ 2) • F (S y)) ≤ _
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        ← dist_eq_norm]
      have hSd : dist (S x) (S y) ≤ dist x y := by
        rw [poissonChart_dist (0 : Vec d) a hρ.le]
        exact mul_le_of_le_one_left dist_nonneg (by norm_num)
      exact (mul_le_of_le_one_left dist_nonneg (by norm_num)).trans
        ((poisson_holder_iff_dist.mp hH _ (hSM hx) _ (hSM hy)).trans
          (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow dist_nonneg hSd α.coe_nonneg) H.coe_nonneg))
    have hweakW :=
      weakPoisson_affine_pullback_of_ball_subset u F a (1 / 32) hBopen.measurableSet hρ hball hweak
    obtain ⟨hW₂, hWh, hWH⟩ := hh m W F' M N H hW hWM hN' hH'
      (by simpa only [W, Function.comp_apply, F', hS] using hweakW)
    have huWR : u = W ∘ R := by
      funext x
      exact (congrArg u (hSR x)).symm
    have hJet (x : Vec d) (hx : x ∈ E) :
        J x = (1024 : ℝ) • fderiv ℝ (fderiv ℝ W) (R x) := by
      change fderiv ℝ (fderiv ℝ u) x = _
      conv_lhs => rw [huWR]
      simpa only [show (32 : ℝ) * 32 = 1024 by norm_num] using
        poissonChart_second a (0 : Vec d) 32 Metric.isOpen_ball hW₂ (hRM hx)
    refine ⟨?_, ?_, ?_⟩
    · rw [huWR]
      exact hW₂.comp (poissonChart_contDiff a 0 32).contDiffOn hRM
    · intro x hx
      rw [hJet x hx]
      exact (poisson_hessian_smul_norm_le 1024 (by norm_num) _).trans
        (mul_le_mul_of_nonneg_left (hWh _ (hRM hx)) (by norm_num))
    · intro x hx y hy
      let Lx := fderiv ℝ (fderiv ℝ W) (R x)
      let Ly := fderiv ℝ (fderiv ℝ W) (R y)
      have hscale : dist (J x) (J y) ≤ 1024 * dist Lx Ly := by
        rw [hJet x hx, hJet y hy]
        change dist ((1024 : ℝ) • Lx) ((1024 : ℝ) • Ly) ≤ 1024 * dist Lx Ly
        calc
          dist ((1024 : ℝ) • Lx) ((1024 : ℝ) • Ly) =
              ‖(1024 : ℝ) • Lx - (1024 : ℝ) • Ly‖ :=
            dist_eq_norm ((1024 : ℝ) • Lx) ((1024 : ℝ) • Ly)
          _ = ‖(1024 : ℝ) • (Lx - Ly)‖ :=
            congrArg (fun T : Vec d →L[ℝ] (Vec d →L[ℝ] Vec m) => ‖T‖)
              (smul_sub (1024 : ℝ) Lx Ly).symm
          _ ≤ 1024 * ‖Lx - Ly‖ := poisson_hessian_smul_norm_le 1024 (by norm_num) _
          _ = 1024 * dist Lx Ly := congrArg (fun t : ℝ => 1024 * t) (dist_eq_norm Lx Ly).symm
      have hp : dist (R x) (R y) ^ (α : ℝ) ≤ 32 * dist x y ^ (α : ℝ) := by
        rw [poissonChart_dist a 0 (by norm_num : (0 : ℝ) ≤ 32),
          Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) dist_nonneg]
        exact mul_le_mul_of_nonneg_right (hαpow (by norm_num)) (by positivity)
      calc
        dist (J x) (J y) ≤ 1024 * dist Lx Ly := hscale
        _ ≤ 1024 * ((A : ℝ) * dist (R x) (R y) ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (poisson_holder_iff_dist.mp hWH _ (hRM hx) _ (hRM hy)) (by norm_num)
        _ ≤ 1024 * ((A : ℝ) * (32 * dist x y ^ (α : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp A.coe_nonneg) (by norm_num)
        _ = _ := by ring

  have hcenter (x : Vec d) : x ∈ Metric.ball x (1 / 64) :=
    Metric.mem_ball_self (by norm_num)
  have hsup (x : Vec d) (hx : x ∈ B') : ‖J x‖ ≤ 1024 * (A : ℝ) :=
    (hlocal x hx).2.1 x (hcenter x)
  have hC : (↑(((131072 : ℝ≥0) * Ch) * Q) : ℝ) = 131072 * (A : ℝ) := by
    simp only [A, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  refine ⟨?_, ?_, poisson_holder_iff_dist.mpr ?_⟩
  · intro x hx
    exact ((hlocal x hx).1.contDiffAt
      (Metric.isOpen_ball.mem_nhds (hcenter x))).contDiffWithinAt
  · intro x hx
    rw [show M + N + H = Q from rfl, hC]
    exact (hsup x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) A.coe_nonneg)
  · intro x hx y hy
    change dist (J x) (J y) ≤ (↑(((131072 : ℝ≥0) * Ch) * Q) : ℝ) * dist x y ^ (α : ℝ)
    rw [hC]
    have hp₀ : 0 ≤ dist x y ^ (α : ℝ) := by positivity
    by_cases hxy : dist x y < 1 / 64
    · have hy' : y ∈ Metric.ball x (1 / 64) := by
        apply Metric.mem_ball.mpr
        rwa [dist_comm]
      exact ((hlocal x hx).2.2 x (hcenter x) y hy').trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) A.coe_nonneg) hp₀)
    · have hpow : 1 ≤ 64 * dist x y ^ (α : ℝ) := by
        have hbase : 1 ≤ (64 : ℝ) * dist x y := by linarith [le_of_not_gt hxy]
        have h₁ : 1 ≤ ((64 : ℝ) * dist x y) ^ (α : ℝ) := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hbase α.coe_nonneg
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 64) dist_nonneg] at h₁
        exact h₁.trans (mul_le_mul_of_nonneg_right (hαpow (by norm_num)) hp₀)
      calc
        dist (J x) (J y) = ‖J x - J y‖ := dist_eq_norm (J x) (J y)
        _ ≤ ‖J x‖ + ‖J y‖ := norm_sub_le (J x) (J y)
        _ ≤ 1024 * (A : ℝ) + 1024 * (A : ℝ) := add_le_add (hsup x hx) (hsup y hy)
        _ = 2048 * (A : ℝ) := by ring
        _ ≤ (2048 * (A : ℝ)) * (64 * dist x y ^ (α : ℝ)) :=
          le_mul_of_one_le_right (by positivity) hpow
        _ = _ := by ring

end Schauder
