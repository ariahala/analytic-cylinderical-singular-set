import Schauder.PDE.Interior.Poisson.InteriorWeakPoissonFirstGradient
import Schauder.PDE.Interior.InteriorWeakDivergenceAECongruence
import Schauder.PDE.Heat.Kernel.GaussianMoment

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace NNReal Topology

private noncomputable def poissonTestDirection {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Vec d → Y) (e : Vec d) (x : Vec d) : Y :=
  fderiv ℝ f x e

private theorem poissonTestDirection_smooth {d : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) (e : Vec d) :
    ContDiff ℝ ∞ (poissonTestDirection f e) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ f) := by
    first
    | exact hf.fderiv_right (by simp)
    | exact hf.fderiv (by simp)
  exact (ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp h

private theorem poissonTestDirection_comm {d : ℕ} {f : Vec d → ℝ}
    (hf : ContDiff ℝ ∞ f) (a b : Vec d) :
    poissonTestDirection (poissonTestDirection f a) b =
      poissonTestDirection (poissonTestDirection f b) a := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := by
    first
    | exact hf.fderiv_right (by simp)
    | exact hf.fderiv (by simp)
  funext x
  have hEval (v w : Vec d) :
      poissonTestDirection (poissonTestDirection f v) w x =
        fderiv ℝ (fderiv ℝ f) x w v := by
    have h := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x
      ((hf'.differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun L : Vec d →L[ℝ] ℝ => L w) h.fderiv
  rw [hEval, hEval]
  have hs : IsSymmSndFDerivAt ℝ f x := by
    first
    | exact hf.contDiffAt.isSymmSndFDerivAt (by simp)
    | exact hf.contDiffAt.isSymmSndFDerivAt
    | exact hf.isSymmSndFDerivAt (by simp) x
  first
  | exact hs b a
  | exact (hs a b).symm

private theorem poissonTestDirection_sum {d : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Vec d → ℝ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (e : Vec d) :
    ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i x) ∧
      poissonTestDirection (fun x => ∑ i ∈ s, f i x) e =
        fun x => ∑ i ∈ s, poissonTestDirection (f i) e x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      refine ⟨contDiff_const, ?_⟩
      funext x
      change fderiv ℝ (fun _ : Vec d => (0 : ℝ)) x e = 0
      simp [fderiv_const]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hf i).add ih.1, ?_⟩
      funext x
      have h := (((hf i).differentiable (by simp) x).hasFDerivAt).add
        ((ih.1.differentiable (by simp) x).hasFDerivAt)
      calc
        poissonTestDirection (fun y => f i y + ∑ j ∈ s, f j y) e x =
            poissonTestDirection (f i) e x +
              poissonTestDirection (fun y => ∑ j ∈ s, f j y) e x :=
          congrArg (fun L : Vec d →L[ℝ] ℝ => L e) h.fderiv
        _ = _ := by rw [ih.2]

private theorem poissonTestDirection_zero_off {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K : Set (Vec d)} (hK : IsClosed K) {f : Vec d → Y}
    (hf : ∀ x ∉ K, f x = 0) (e : Vec d) (x : Vec d) (hx : x ∉ K) :
    poissonTestDirection f e x = 0 := by
  have h : f =ᶠ[𝓝 x] (fun _ => (0 : Y)) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hf y hy
  change fderiv ℝ f x e = 0
  rw [h.fderiv_eq]
  simp [fderiv_const]

private theorem poissonTest_tsupport_subset {d : ℕ} {Y : Type*} [Zero Y]
    {K : Set (Vec d)} (hK : IsClosed K) {f : Vec d → Y}
    (hf : ∀ x ∉ K, f x = 0) : tsupport f ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra h
  exact hx (hf x h)

private theorem poissonTest_indicator_zero_off {d : ℕ} {Y : Type*} [Zero Y]
    {B K : Set (Vec d)} {f : Vec d → Y} (hf : ∀ x ∉ K, f x = 0) :
    ∀ x ∉ K, B.indicator f x = 0 := by
  intro x hx
  by_cases h : x ∈ B
  · rw [indicator_of_mem h, hf x hx]
  · exact indicator_of_notMem h _

private theorem poissonTest_integrableOn {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {B K : Set (Vec d)} (hB : IsOpen B) (hK : IsCompact K) (hKB : K ⊆ B)
    {f : Vec d → Y} (hf : ContinuousOn f B) (hz : ∀ x ∉ K, f x = 0) :
    IntegrableOn f B volume := by
  have hz' : ∀ x ∉ K, B.indicator f x = 0 := poissonTest_indicator_zero_off hz
  have hc : Continuous (B.indicator f) := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases hx : x ∈ B
    · have heq : B.indicator f =ᶠ[𝓝 x] f := by
        filter_upwards [hB.mem_nhds hx] with y hy using indicator_of_mem hy f
      have h := (hf x hx).continuousAt (hB.mem_nhds hx)
      first | exact h.congr heq.symm | exact h.congr heq
    · have hxK : x ∉ K := fun hk => hx (hKB hk)
      have heq : B.indicator f =ᶠ[𝓝 x] (fun _ => (0 : Y)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy using hz' y hy
      exact continuousAt_const.congr heq.symm
  exact (integrable_indicator_iff hB.measurableSet).1
    (hc.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset isClosed_closure (poissonTest_tsupport_subset hK.isClosed hz')))

private theorem poissonTest_integral_direction_zero {d m : ℕ}
    {g : Vec d → Vec m} (e : Vec d) (hg : Differentiable ℝ g)
    (h0 : Integrable g volume) (h1 : Integrable (poissonTestDirection g e) volume) :
    (∫ x, poissonTestDirection g e x ∂volume) = 0 := by
  let I := ∫ x, poissonTestDirection g e x ∂volume
  let L : Vec m →L[ℝ] ℝ := innerSL ℝ I
  have hchain : (fun x => fderiv ℝ ((L : Vec m → ℝ) ∘ g) x e) =
      fun x => L (poissonTestDirection g e x) := by
    funext x
    exact congrArg (fun T : Vec d →L[ℝ] ℝ => T e)
      (L.hasFDerivAt.comp x (hg x).hasFDerivAt).fderiv
  have hcomp : Integrable (fun x => fderiv ℝ ((L : Vec m → ℝ) ∘ g) x e) volume := by
    rw [hchain]
    exact L.integrable_comp h1
  have hz : (∫ x, L (poissonTestDirection g e x) ∂volume) = 0 := by
    rw [← hchain]
    exact integral_directional_derivative_eq_zero volume e (L.differentiable.comp hg)
      (L.integrable_comp h0) hcomp
  have hL : L I = 0 := by
    have h := L.integral_comp_comm h1
    first | exact h.trans hz | exact h.symm.trans hz
  have hinner : ⟪I, I⟫_ℝ = 0 := hL
  exact inner_self_eq_zero.mp hinner

/-- A constant directional derivative of a weak Poisson solution satisfies
the unit-ball divergence equation with the corresponding flux columns. -/
theorem weakDivergence_directionalDerivative_of_weakPoisson
    {d m : ℕ} (u F : Vec d → Vec m) (e : Vec d) (M : ℝ≥0)
    (hu : ContDiffOn ℝ 1 u (Metric.ball 0 1))
    (hF : AEStronglyMeasurable F (volume.restrict (Metric.ball 0 1)))
    (hM : ∀ x ∈ Metric.ball 0 1, ‖F x‖ ≤ (M : ℝ))
    (hPoisson :
      ∀ ψ : Vec d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        tsupport ψ ⊆ Metric.ball 0 1 →
        let b : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
        (∫ x in Metric.ball 0 1, (∑ j : Fin d,
          fderiv ℝ (fun z => fderiv ℝ ψ z (b j)) x (b j)) • u x ∂volume) =
          ∫ x in Metric.ball 0 1, ψ x • F x ∂volume) :
    UnitBallWeakDivergence (fun x => fderiv ℝ u x e)
      (fun j x => ((EuclideanSpace.basisFun (Fin d) ℝ).repr e j) • F x) := by
  let B : Set (Vec d) := Metric.ball 0 1
  let b : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
  let D := @poissonTestDirection d ℝ _ _
  let lap (f : Vec d → ℝ) (x : Vec d) : ℝ := ∑ j : Fin d, D (D f (b j)) (b j) x
  change ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    (∫ x in B, lap φ x • poissonTestDirection u e x ∂volume) =
      -∑ j : Fin d, ∫ x in B, D φ (b j) x • (b.repr e j • F x) ∂volume
  intro φ hφ hφc hφB
  let K : Set (Vec d) := tsupport φ
  have hK : IsCompact K := hφc
  have hB : IsOpen B := Metric.isOpen_ball
  have hφ0 : ∀ x ∉ K, φ x = 0 := by
    intro x hx
    by_contra hn
    exact hx (subset_closure hn)
  have hD (j : Fin d) : ContDiff ℝ ∞ (D φ (b j)) :=
    poissonTestDirection_smooth hφ (b j)
  have hD0 (j : Fin d) : ∀ x ∉ K, D φ (b j) x = 0 :=
    poissonTestDirection_zero_off hK.isClosed hφ0 (b j)
  have hLapSum := poissonTestDirection_sum Finset.univ
    (fun j : Fin d => D (D φ (b j)) (b j))
    (fun j => poissonTestDirection_smooth (hD j) (b j)) e
  have hLap : ContDiff ℝ ∞ (lap φ) := hLapSum.1
  have hLap0 : ∀ x ∉ K, lap φ x = 0 := by
    intro x hx
    apply Finset.sum_eq_zero
    intro j _
    exact poissonTestDirection_zero_off hK.isClosed (hD0 j) (b j) x hx
  have hComm : D (lap φ) e = lap (D φ e) := by
    rw [show D (lap φ) e = (fun x => ∑ j : Fin d, D (D (D φ (b j)) (b j)) e x) from
      hLapSum.2]
    funext x
    apply Finset.sum_congr rfl
    intro j _
    have houter : D (D (D φ (b j)) (b j)) e = D (D (D φ (b j)) e) (b j) :=
      poissonTestDirection_comm (hD j) (b j) e
    have hinner : D (D φ (b j)) e = D (D φ e) (b j) :=
      poissonTestDirection_comm hφ (b j) e
    rw [houter, hinner]
  have hψ0 : ∀ x ∉ K, D φ e x = 0 :=
    poissonTestDirection_zero_off hK.isClosed hφ0 e
  have hψK : tsupport (D φ e) ⊆ K := poissonTest_tsupport_subset hK.isClosed hψ0
  have hp := hPoisson (D φ e) (poissonTestDirection_smooth hφ e)
    (hK.of_isClosed_subset isClosed_closure hψK) (hψK.trans hφB)
  change (∫ x in B, lap (D φ e) x • u x ∂volume) =
    ∫ x in B, D φ e x • F x ∂volume at hp
  let g : Vec d → Vec m := B.indicator (fun x => lap φ x • u x)
  have hg0 : ∀ x ∉ K, g x = 0 :=
    poissonTest_indicator_zero_off (fun x hx => by rw [hLap0 x hx, zero_smul])
  have hlocal (x : Vec d) (hx : x ∈ B) :
      g =ᶠ[𝓝 x] (fun y => lap φ y • u y) := by
    filter_upwards [hB.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hg : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x ∈ B
    · have hl : ContDiffAt ℝ 1 (lap φ) x := (hLap.of_le (by simp)).contDiffAt
      have h := hl.smul (hu.contDiffAt (hB.mem_nhds hx))
      first
      | exact h.congr_of_eventuallyEq (hlocal x hx)
      | exact h.congr_of_eventuallyEq (hlocal x hx).symm
    · have hxK : x ∉ K := fun hk => hx (hφB hk)
      have heq : g =ᶠ[𝓝 x] (fun _ => (0 : Vec m)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hxK] with y hy using hg0 y hy
      have hc : ContDiffAt ℝ 1 (fun _ : Vec d => (0 : Vec m)) x := contDiffAt_const
      first | exact hc.congr_of_eventuallyEq heq | exact hc.congr_of_eventuallyEq heq.symm
  have hg1c : Continuous (poissonTestDirection g e) := by
    have hg' : ContDiff ℝ 0 (fderiv ℝ g) := by
      first
      | exact hg.fderiv_right (by simp)
      | exact hg.fderiv (by simp)
    exact (ContinuousLinearMap.apply ℝ (Vec m) e).continuous.comp hg'.continuous
  have hg1z : ∀ x ∉ K, poissonTestDirection g e x = 0 :=
    poissonTestDirection_zero_off hK.isClosed hg0 e
  have hg1 : Integrable (poissonTestDirection g e) volume :=
    hg1c.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset isClosed_closure (poissonTest_tsupport_subset hK.isClosed hg1z))
  have hzero := poissonTest_integral_direction_zero e (hg.differentiable (by simp))
    (hg.continuous.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset isClosed_closure (poissonTest_tsupport_subset hK.isClosed hg0))) hg1
  have hzeroB : (∫ x in B, poissonTestDirection g e x ∂volume) = 0 := by
    rw [← integral_indicator hB.measurableSet]
    have hi : B.indicator (poissonTestDirection g e) = poissonTestDirection g e := by
      funext x
      by_cases hx : x ∈ B
      · exact indicator_of_mem hx _
      · rw [indicator_of_notMem hx, hg1z x (fun hk => hx (hφB hk))]
    rw [hi]
    exact hzero
  have hder (x : Vec d) (hx : x ∈ B) :
      poissonTestDirection g e x =
        lap φ x • poissonTestDirection u e x + D (lap φ) e x • u x := by
    have h := ((hLap.differentiable (by simp) x).hasFDerivAt).smul
      (((hu.contDiffAt (hB.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt)
    have hf : fderiv ℝ g x = fderiv ℝ (fun y => lap φ y • u y) x :=
      (hlocal x hx).fderiv_eq
    change fderiv ℝ g x e = _
    rw [hf]
    change fderiv ℝ (lap φ • u) x e = _
    simpa [D, poissonTestDirection, add_comm] using
      (congrArg (fun T : Vec d →L[ℝ] Vec m => T e) h.fderiv)
  have hother : IntegrableOn (fun x => D (lap φ) e x • u x) B volume :=
    poissonTest_integrableOn hB hK hφB
      ((poissonTestDirection_smooth hLap e).continuous.continuousOn.smul hu.continuousOn)
      (fun x hx => by
        rw [show D (lap φ) e x = 0 from
          poissonTestDirection_zero_off hK.isClosed hLap0 e x hx, zero_smul])
  have hfirst : IntegrableOn (fun x => lap φ x • poissonTestDirection u e x) B volume := by
    refine (hg1.restrict.sub hother).congr ?_
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
    change poissonTestDirection g e x - (D (lap φ) e x • u x) = _
    rw [hder x hx, add_sub_cancel_right]
  have hparts :
      (∫ x in B, lap φ x • poissonTestDirection u e x ∂volume) +
        (∫ x in B, D (lap φ) e x • u x ∂volume) = 0 := by
    rw [← integral_add hfirst hother]
    refine Eq.trans (integral_congr_ae ?_) hzeroB
    filter_upwards [ae_restrict_mem hB.measurableSet] with x hx using (hder x hx).symm
  have hfluxInt (j : Fin d) :
      IntegrableOn (fun x => D φ (b j) x • (b.repr e j • F x)) B volume := by
    have hj : Integrable (D φ (b j)) (volume.restrict B) :=
      ((hD j).continuous.integrable_of_hasCompactSupport
        (hK.of_isClosed_subset isClosed_closure
          (poissonTest_tsupport_subset hK.isClosed (hD0 j)))).restrict
    have hcol : AEStronglyMeasurable (fun x => b.repr e j • F x) (volume.restrict B) :=
      hF.const_smul (b.repr e j)
    have hprod : AEStronglyMeasurable
        (fun x => D φ (b j) x • (b.repr e j • F x)) (volume.restrict B) :=
      (hD j).continuous.aestronglyMeasurable.smul hcol
    exact (hj.norm.const_mul (|b.repr e j| * (M : ℝ))).mono' hprod (by
      filter_upwards [ae_restrict_mem hB.measurableSet] with x hx
      change ‖D φ (b j) x • (b.repr e j • F x)‖ ≤
        |b.repr e j| * (M : ℝ) * ‖D φ (b j) x‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs (b.repr e j)]
      calc
        _ ≤ ‖D φ (b j) x‖ * (|b.repr e j| * (M : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hM x hx) (abs_nonneg _)) (norm_nonneg _)
        _ = _ := mul_comm _ _)
  have hpoint (x : Vec d) :
      D φ e x • F x = ∑ j : Fin d, D φ (b j) x • (b.repr e j • F x) := by
    have he : (∑ j : Fin d, b.repr e j • b j) = e := b.sum_repr e
    have hdir : D φ e x = ∑ j : Fin d, b.repr e j * D φ (b j) x := by
      change fderiv ℝ φ x e = _
      conv_lhs => rw [← he]
      simp only [map_sum, map_smul, smul_eq_mul, D, poissonTestDirection]
    rw [hdir, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    rw [smul_smul, mul_comm]
  have hflux : (∫ x in B, D φ e x • F x ∂volume) =
      ∑ j : Fin d, ∫ x in B, D φ (b j) x • (b.repr e j • F x) ∂volume := by
    simp_rw [hpoint]
    first
    | exact integral_finset_sum _ (fun j _ => hfluxInt j)
    | exact integral_finsetSum _ (fun j _ => hfluxInt j)
  rw [hComm, hp, hflux] at hparts
  exact (eq_neg_iff_add_eq_zero).2 hparts

end Schauder
