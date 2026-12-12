import Schauder.PDE.Interior.InteriorWeakDataSplitReconstruction
import Schauder.PDE.Heat.Representation.HeatEndpointScalarSeparatedHolderFlux
import Schauder.PDE.Interior.InteriorSchauderCutoffGeometry
import Schauder.PDE.Interior.InteriorSchauderScalarCutoffSource

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

private theorem cutoff_bound_on_unitBall {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : Vec n → E} (hf : Continuous f) :
    ∃ b : ℝ≥0, ∀ x ∈ Metric.ball (0 : Vec n) 1, ‖f x‖ ≤ (b : ℝ) := by
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_ball (0 : E)).mp
    ((isCompact_closedBall (0 : Vec n) 1).image hf).isBounded
  refine ⟨⟨max r 0, le_max_right _ _⟩, fun x hx => ?_⟩
  have hmem := hr (mem_image_of_mem f (Metric.ball_subset_closedBall hx))
  have hlt : ‖f x‖ < r := by
    simpa only [Metric.mem_ball, dist_zero_right] using hmem
  exact hlt.le.trans (le_max_left _ _)

private theorem cutoff_holder_pair_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (L α : ℝ≥0) (f : E → F) (x y : E) :
    edist (f x) (f y) ≤ (L : ℝ≥0∞) * edist x y ^ (α : ℝ) ↔
      ‖f x - f y‖ ≤ (L : ℝ) * dist x y ^ (α : ℝ) := by
  simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe]
  rw [← NNReal.coe_le_coe]
  simp only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm]

/-- A bounded Lipschitz cutoff has a global Hölder bound, including across
the boundary of its support. -/
private theorem cutoff_holder_of_bounded_lipschitz {n : ℕ} {η : Vec n → ℝ}
    {b b₁ α : ℝ≥0} (hα : α ≤ 1)
    (hb : ∀ x, ‖η x‖ ≤ (b : ℝ)) (hLip : LipschitzWith b₁ η)
    (x y : Vec n) :
    ‖η x - η y‖ ≤ (↑(b₁ + 2 * b) : ℝ) * dist x y ^ (α : ℝ) := by
  have hαReal : (α : ℝ) ≤ 1 := by exact_mod_cast hα
  by_cases hxy : x = y
  · subst y
    rw [sub_self, norm_zero]
    exact mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  by_cases hd : dist x y ≤ 1
  · have hp : dist x y ≤ dist x y ^ (α : ℝ) := by
      calc
        dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hd hαReal
    calc
      ‖η x - η y‖ ≤ (b₁ : ℝ) * dist x y := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul x y
      _ ≤ (b₁ : ℝ) * dist x y ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left hp b₁.coe_nonneg
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_add_of_nonneg_right zero_le))
        (Real.rpow_nonneg dist_nonneg _)
  · have hp : 1 ≤ dist x y ^ (α : ℝ) :=
      Real.one_le_rpow (le_of_lt (lt_of_not_ge hd)) α.coe_nonneg
    calc
      ‖η x - η y‖ ≤ ‖η x‖ + ‖η y‖ := norm_sub_le _ _
      _ ≤ (b : ℝ) + (b : ℝ) := add_le_add (hb x) (hb y)
      _ ≤ (↑(b₁ + 2 * b) : ℝ) := by
        rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, two_mul]
        exact le_add_of_nonneg_left b₁.coe_nonneg
      _ ≤ _ := le_mul_of_one_le_right (NNReal.coe_nonneg _) hp

private theorem cutoff_indicator_smul_holder {n m : ℕ} {Ω : Set (Vec n)}
    {η : Vec n → ℝ} {a : Vec n → Vec m} {b Ba K L α : ℝ≥0}
    (hzero : ∀ x ∉ Ω, η x = 0) (hb : ∀ x, ‖η x‖ ≤ (b : ℝ))
    (hη : ∀ x y, ‖η x - η y‖ ≤ (L : ℝ) * dist x y ^ (α : ℝ))
    (ha : HolderOnWith K α a Ω) (hBa : ∀ x ∈ Ω, ‖a x‖ ≤ (Ba : ℝ)) :
    HolderWith (b * K + L * Ba) α (fun x => η x • Ω.indicator a x) := by
  let F : Vec n → Vec m := fun x => η x • Ω.indicator a x
  have hin (x : Vec n) (hx : x ∈ Ω) : F x = η x • a x := by
    simp only [F, indicator_of_mem hx]
  have hout (x : Vec n) (hx : x ∉ Ω) : F x = 0 := by
    simp only [F, indicator_of_notMem hx, smul_zero]
  have hcross (x y : Vec n) (hx : x ∈ Ω) (hy : y ∉ Ω) :
      ‖F x - F y‖ ≤ (↑(b * K + L * Ba) : ℝ) * dist x y ^ (α : ℝ) := by
    have hηx : ‖η x‖ ≤ (L : ℝ) * dist x y ^ (α : ℝ) := by
      simpa only [hzero y hy, sub_zero] using hη x y
    rw [hin x hx, hout y hy, sub_zero, norm_smul]
    calc
      ‖η x‖ * ‖a x‖ ≤ ((L : ℝ) * dist x y ^ (α : ℝ)) * (Ba : ℝ) :=
        mul_le_mul hηx (hBa x hx) (norm_nonneg _) (by positivity)
      _ = (↑(L * Ba) : ℝ) * dist x y ^ (α : ℝ) := by
        rw [NNReal.coe_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (NNReal.coe_le_coe.mpr (le_add_of_nonneg_left zero_le))
        (Real.rpow_nonneg dist_nonneg _)
  intro x y
  apply (cutoff_holder_pair_iff (b * K + L * Ba) α F x y).2
  by_cases hx : x ∈ Ω <;> by_cases hy : y ∈ Ω
  · have hainc := (cutoff_holder_pair_iff K α a x y).1 (ha x hx y hy)
    have heq : η x • a x - η y • a y =
        η x • (a x - a y) + (η x - η y) • a y := by
      rw [smul_sub, sub_smul]
      abel
    rw [hin x hx, hin y hy, heq]
    calc
      ‖η x • (a x - a y) + (η x - η y) • a y‖ ≤
          ‖η x‖ * ‖a x - a y‖ + ‖η x - η y‖ * ‖a y‖ := by
        simpa only [norm_smul] using norm_add_le (η x • (a x - a y)) ((η x - η y) • a y)
      _ ≤ (b : ℝ) * ((K : ℝ) * dist x y ^ (α : ℝ)) +
          ((L : ℝ) * dist x y ^ (α : ℝ)) * (Ba : ℝ) :=
        add_le_add (mul_le_mul (hb x) hainc (norm_nonneg _) b.coe_nonneg)
          (mul_le_mul (hη x y) (hBa y hy) (norm_nonneg _) (by positivity))
      _ = _ := by
        simp only [NNReal.coe_add, NNReal.coe_mul]
        ring
  · exact hcross x y hx hy
  · rw [norm_sub_rev, dist_comm x y]
    exact hcross y x hy hx
  · rw [hout x hx, hout y hy, sub_zero, norm_zero]
    exact mul_nonneg (NNReal.coe_nonneg _) (Real.rpow_nonneg dist_nonneg _)

/-- The interior divergence-form Schauder estimate, with a constant independent
of the target dimension. -/
theorem interior_schauder_weak_divergence
    (n : ℕ) (α : ℝ≥0) (hn : 1 ≤ n) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (u : Vec n → Vec m) (A : Fin n → Vec n → Vec m)
      (Bu Ba K : ℝ≥0),
      let Ω : Set (Vec n) := Metric.ball 0 1
      let Ω' : Set (Vec n) := Metric.ball 0 (3 / 4)
      AEStronglyMeasurable u (volume.restrict Ω) →
      (∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ (Bu : ℝ)) →
      (∀ i, HolderOnWith K α (A i) Ω) →
      (∀ i x, x ∈ Ω → ‖A i x‖ ≤ (Ba : ℝ)) →
      (∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
        (∫ x in Ω, (∑ i : Fin n,
          fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
          -∑ i : Fin n, ∫ x in Ω, fderiv ℝ φ x (e i) • A i x) →
      ∃ v : Vec n → Vec m,
        v =ᵐ[volume.restrict Ω'] u ∧ ContDiffOn ℝ 1 v Ω' ∧
          (∀ x ∈ Ω', ‖fderiv ℝ v x‖ ≤ (↑(C * (Bu + Ba + K)) : ℝ)) ∧
          HolderOnWith (C * (Bu + Ba + K)) α (fderiv ℝ v) Ω' := by
  obtain ⟨η, hη, hηc, hηΩ, hηone, _⟩ := exists_interiorSchauder_cutoff_with_separation n
  let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
  let d (i : Fin n) (x : Vec n) := fderiv ℝ η x (e i)
  let lap (x : Vec n) := ∑ i : Fin n, fderiv ℝ (d i) x (e i)
  have hη₂ : ContDiff ℝ 2 η := hη.of_le (by decide)
  have hgrad : ContDiff ℝ 1 (fderiv ℝ η) := hη₂.fderiv_right (by norm_num)
  have hd (i : Fin n) : ContDiff ℝ 1 (d i) := hgrad.clm_apply contDiff_const
  have hlap : Continuous lap := by
    apply continuous_finsetSum
    intro i _
    have hi : ContDiff ℝ 0 (fun x : Vec n => fderiv ℝ (d i) x (e i)) :=
      ((hd i).fderiv_right (by norm_num)).clm_apply contDiff_const
    exact hi.continuous
  have hηoff (x : Vec n) (hx : x ∉ tsupport η) : η x = 0 := by
    by_contra h
    exact hx (subset_closure (show x ∈ Function.support η from h))
  have hgradOff (x : Vec n) (hx : x ∉ tsupport η) : fderiv ℝ η x = 0 := by
    have heq : η =ᶠ[𝓝 x] (fun _ : Vec n => (0 : ℝ)) := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
        (show x ∈ (tsupport η)ᶜ from hx)] with y hy
      exact hηoff y hy
    rw [heq.fderiv_eq (𝕜 := ℝ)]
    simp
  obtain ⟨b, hbOn⟩ := cutoff_bound_on_unitBall hη.continuous
  obtain ⟨b₁, hb₁On⟩ := cutoff_bound_on_unitBall hgrad.continuous
  obtain ⟨b₂, hb₂On⟩ := cutoff_bound_on_unitBall hlap
  have hb (x : Vec n) : ‖η x‖ ≤ (b : ℝ) := by
    by_cases hx : x ∈ Metric.ball (0 : Vec n) 1
    · exact hbOn x hx
    · rw [hηoff x (fun hs => hx (hηΩ hs)), norm_zero]
      exact b.coe_nonneg
  have hb₁ (x : Vec n) : ‖fderiv ℝ η x‖ ≤ (b₁ : ℝ) := by
    by_cases hx : x ∈ Metric.ball (0 : Vec n) 1
    · exact hb₁On x hx
    · rw [hgradOff x (fun hs => hx (hηΩ hs)), norm_zero]
      exact b₁.coe_nonneg
  have hdBound (i : Fin n) (x : Vec n) : ‖d i x‖ ≤ (b₁ : ℝ) := by
    calc
      ‖d i x‖ ≤ ‖fderiv ℝ η x‖ * ‖e i‖ := (fderiv ℝ η x).le_opNorm (e i)
      _ = ‖fderiv ℝ η x‖ := by rw [e.orthonormal.norm_eq_one i, mul_one]
      _ ≤ _ := hb₁ x
  have hLip : LipschitzWith b₁ η := by
    apply lipschitzWith_of_nnnorm_fderiv_le (hη.differentiable (by simp))
    intro x
    exact NNReal.coe_le_coe.mp (hb₁ x)
  let Lη : ℝ≥0 := b₁ + 2 * b
  have hηHold (x y : Vec n) :
      ‖η x - η y‖ ≤ (Lη : ℝ) * dist x y ^ (α : ℝ) :=
    cutoff_holder_of_bounded_lipschitz hα₁.le hb hLip x y
  have hsecond (i : Fin n) (x : Vec n) :
      fderiv ℝ (d i) x (e i) = fderiv ℝ (fderiv ℝ η) x (e i) (e i) := by
    have hconst : HasFDerivAt (fun _ : Vec n => e i) (0 : Vec n →L[ℝ] Vec n) x :=
      hasFDerivAt_const _ _
    have hf := (((hgrad.differentiable (by norm_num)) x).hasFDerivAt).clm_apply hconst
    change fderiv ℝ (fun y : Vec n => fderiv ℝ η y (e i)) x (e i) = _
    simp [hf.fderiv]
  have hsep (y : Vec n) (hy : y ∈ Metric.ball (0 : Vec n) (3 / 4 + 1 / 8)) :
      fderiv ℝ η y = 0 := by
    have hy' : y ∈ Metric.ball (0 : Vec n) (7 / 8) := by
      convert hy using 1 <;> norm_num
    have heq : η =ᶠ[𝓝 y] (fun _ : Vec n => (1 : ℝ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hy'] with z hz
      exact hηone z hz
    rw [heq.fderiv_eq (𝕜 := ℝ)]
    simp
  obtain ⟨C₀, hheat⟩ :=
    exists_heatEndpoint_sub_scalar_sub_separatedFlux_sub_holderFlux_gradient_bound
      n hn α hα hα₁ (δ := 1 / 8) (by norm_num)
  let C : ℝ≥0 := C₀ * (b + ((n : ℝ≥0) * b₁ + b₂) + 2 * b₁ + (b + Lη))
  refine ⟨C, ?_⟩
  intro m u A Bu Ba K Ω Ω' hu hBu hA hBa htest
  have hweak : UnitBallWeakDivergence u A := by
    unfold UnitBallWeakDivergence
    exact htest
  unfold UnitBallWeakDivergence at hweak
  have hηone' (x : Vec n) (hx : x ∈ Ω') : η x = 1 :=
    hηone x (Metric.mem_ball.mpr ((Metric.mem_ball.mp hx).trans (by norm_num)))
  obtain ⟨U, hUm, hUi, _, _, hUb, _, hrep⟩ :=
    exists_ae_interior_split_reconstruction_of_unitBall_weakData
      n α hn hα hα₁ m u A Bu Ba K hu hBu hA hBa hweak η hη hηc hηΩ hηone'
  let A₀ (i : Fin n) : Vec n → Vec m := Ω.indicator (A i)
  let w (x : Vec n) : Vec m := η x • U x
  let Fh (i : Fin n) (x : Vec n) : Vec m := η x • A₀ i x
  let Fr (i : Fin n) (x : Vec n) : Vec m := (2 * d i x) • U x
  let S (x : Vec n) : Vec m := -(∑ i : Fin n, d i x • A₀ i x) - lap x • U x
  let W := b * Bu
  let Bs := (n : ℝ≥0) * b₁ * Ba + b₂ * Bu
  let Br := 2 * b₁ * Bu
  let Bh := b * Ba
  let Kh := b * K + Lη * Ba
  have hwBound (x : Vec n) : ‖w x‖ ≤ (W : ℝ) := by
    change ‖η x • U x‖ ≤ (b : ℝ) * (Bu : ℝ)
    rw [norm_smul]
    exact mul_le_mul (hb x) (hUb x) (norm_nonneg _) b.coe_nonneg
  have hw : Integrable w volume := by
    refine (hUi.norm.const_mul (b : ℝ)).mono'
      (hη.continuous.aestronglyMeasurable.smul hUm.aestronglyMeasurable) ?_
    exact Eventually.of_forall fun x => by
      change ‖η x • U x‖ ≤ (b : ℝ) * ‖U x‖
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have hA₀cont (i : Fin n) : ContinuousOn (A₀ i) Ω := by
    have hc : ContinuousOn (A i) Ω := by
      first
      | exact (hA i).continuousOn (ne_of_gt hα)
      | exact (hA i).continuousOn hα
    exact hc.congr (fun x hx => indicator_of_mem hx _)
  have hA₀Bound (i : Fin n) (x : Vec n) : ‖A₀ i x‖ ≤ (Ba : ℝ) := by
    change ‖Ω.indicator (A i) x‖ ≤ (Ba : ℝ)
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact hBa i x hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact Ba.coe_nonneg
  obtain ⟨_, hS, hSBound⟩ :=
    scalarCutoffSource_data (u₀ := U) (A := A₀) (Bu := (Bu : ℝ)) (Ba := (Ba : ℝ))
      (D₁ := (b₁ : ℝ)) (D₂ := (b₂ : ℝ)) hη hηc hηΩ
      hUm.aestronglyMeasurable (fun x _ => hUb x) hA₀cont
      (fun i x _ => hA₀Bound i x) b₁.coe_nonneg b₂.coe_nonneg
      (fun i x _ => hdBound i x) hb₂On
  have hSb : ∀ᵐ x ∂volume, ‖S x‖ ≤ (Bs : ℝ) :=
    Eventually.of_forall fun x => by
      simpa only [Bs, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast] using hSBound x
  have hRm (i : Fin n) : AEStronglyMeasurable (Fr i) volume :=
    (continuous_const.mul (hd i).continuous).aestronglyMeasurable.smul
      hUm.aestronglyMeasurable
  have hRc (i : Fin n) : HasCompactSupport (Fr i) := by
    change IsCompact (tsupport (Fr i))
    apply hηc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra h
    exact hx (by simp only [Fr, d, hgradOff x h, ContinuousLinearMap.zero_apply,
      mul_zero, zero_smul])
  have hRb (i : Fin n) : ∀ᵐ x ∂volume, ‖Fr i x‖ ≤ (Br : ℝ) :=
    Eventually.of_forall fun x => by
      change ‖(2 * d i x) • U x‖ ≤ _
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      simp only [Br, NNReal.coe_mul, NNReal.coe_ofNat]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hdBound i x) (by norm_num))
        (hUb x) (norm_nonneg _) (by positivity)
  have hRsep (i : Fin n) :
      ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec n) (3 / 4 + 1 / 8)), Fr i y = 0 := by
    filter_upwards [ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet]
      with y hy
    simp only [Fr, d, hsep y hy, ContinuousLinearMap.zero_apply, mul_zero, zero_smul]
  have hFHold (i : Fin n) : HolderWith Kh α (Fh i) :=
    cutoff_indicator_smul_holder (fun x hx => hηoff x (fun hs => hx (hηΩ hs)))
      hb hηHold (hA i) (hBa i)
  have hFb (i : Fin n) (x : Vec n) : ‖Fh i x‖ ≤ (Bh : ℝ) := by
    change ‖η x • A₀ i x‖ ≤ (b : ℝ) * (Ba : ℝ)
    rw [norm_smul]
    exact mul_le_mul (hb x) (hA₀Bound i x) (norm_nonneg _) b.coe_nonneg
  let v (x : Vec n) : Vec m :=
    (∫ y, heatKernel 1 (x - y) • w y) -
      (∫ s in (0 : ℝ)..1, (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • S y)) -
      (∑ i : Fin n, ∫ t in Ioc (0 : ℝ) 1,
        ∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • Fr i y) -
      (∫ s in Ioc (0 : ℝ) 1, (2 * s) •
        (∑ i : Fin n, ∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) (e i) • Fh i y))
  have hrep' : v =ᵐ[volume.restrict Ω'] u := by
    have hSform (x : Vec n) : S x =
        -(∑ i : Fin n, d i x • A₀ i x) -
          (∑ i : Fin n, fderiv ℝ (fderiv ℝ η) x (e i) (e i)) • U x := by
      simp only [S, lap, hsecond]
    simpa only [v, hSform] using hrep
  obtain ⟨D, hD, hDsize, hDHold⟩ :=
    hheat m w S W Bs Fr Br hw hS (Eventually.of_forall hwBound) hSb
      hRm hRc hRb hRsep Kh Bh Fh hFHold hFb
  change ∀ x ∈ Ω', HasFDerivAt v (D x) x at hD
  have hDv (x : Vec n) (hx : x ∈ Ω') : fderiv ℝ v x = D x := (hD x hx).fderiv
  let T := Bu + Ba + K
  have huT : Bu ≤ T := (le_add_of_nonneg_right zero_le).trans
    (le_add_of_nonneg_right zero_le)
  have haT : Ba ≤ T := (le_add_of_nonneg_left zero_le).trans
    (le_add_of_nonneg_right zero_le)
  have hkT : K ≤ T := le_add_of_nonneg_left zero_le
  have hscale : C₀ * ((W + Bs + Br) + Kh) ≤ C * T := by
    change C₀ * ((W + Bs + Br) + Kh) ≤
      (C₀ * (b + ((n : ℝ≥0) * b₁ + b₂) + 2 * b₁ + (b + Lη))) * T
    rw [mul_assoc C₀]
    apply mul_le_mul_of_nonneg_left _ zero_le
    calc
      (W + Bs + Br) + Kh ≤
          b * T + ((n : ℝ≥0) * b₁ * T + b₂ * T) + 2 * b₁ * T +
            (b * T + Lη * T) := by
        exact add_le_add
          (add_le_add
            (add_le_add (mul_le_mul_of_nonneg_left huT zero_le)
              (add_le_add (mul_le_mul_of_nonneg_left haT zero_le)
                (mul_le_mul_of_nonneg_left huT zero_le)))
            (mul_le_mul_of_nonneg_left huT zero_le))
          (add_le_add (mul_le_mul_of_nonneg_left hkT zero_le)
            (mul_le_mul_of_nonneg_left haT zero_le))
      _ = (b + ((n : ℝ≥0) * b₁ + b₂) + 2 * b₁ + (b + Lη)) * T := by ring
  have hfinal : HolderOnWith (C * T) α (fderiv ℝ v) Ω' := by
    intro x hx y hy
    apply (cutoff_holder_pair_iff (C * T) α (fderiv ℝ v) x y).2
    rw [hDv x hx, hDv y hy]
    exact ((cutoff_holder_pair_iff (C₀ * ((W + Bs + Br) + Kh)) α D x y).1
      (hDHold x hx y hy)).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hscale)
        (Real.rpow_nonneg dist_nonneg _))
  have hcont : ContinuousOn (fderiv ℝ v) Ω' := by
    first
    | exact hfinal.continuousOn (ne_of_gt hα)
    | exact hfinal.continuousOn hα
  have hopen : IsOpen Ω' := Metric.isOpen_ball
  have hvDiff : ContDiffOn ℝ 1 v Ω' := by
    change ContDiffOn ℝ (0 + 1) v Ω'
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hopen).2 ⟨?_, ?_, ?_⟩
    · exact fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
    · intro h
      simp at h
    · exact contDiffOn_zero.mpr hcont
  refine ⟨v, hrep', hvDiff, ?_, hfinal⟩
  intro x hx
  rw [hDv x hx]
  exact (hDsize x hx).trans (NNReal.coe_le_coe.mpr hscale)

end Schauder
