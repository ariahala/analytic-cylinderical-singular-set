import Schauder.PDE.Interior.Poisson.InteriorWeakPoissonSchauder
import Schauder.PDE.Interior.Poisson.InteriorPoissonDirectionalWeakIdentity
import Schauder.Analysis.Calculus.CutoffLaplacianProduct
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

private theorem coordinateProduct_tsupport_subset {d : ℕ} {K : Set (Vec d)}
    (hK : IsClosed K) {f : Vec d → ℝ} (hf : ∀ x ∉ K, f x = 0) :
    tsupport f ⊆ K := by
  apply closure_minimal _ hK
  intro x hx
  by_contra hxK
  exact hx (hf x hxK)

private theorem coordinateProduct_fderiv_zero_off {d : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set (Vec d)}
    (hK : IsClosed K) {f : Vec d → Y} (hf : ∀ x ∉ K, f x = 0)
    (x : Vec d) (hx : x ∉ K) : fderiv ℝ f x = 0 := by
  have heq : f =ᶠ[𝓝 x] (fun _ => (0 : Y)) := by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy using hf y hy
  rw [heq.fderiv_eq]
  simp [fderiv_const]

private theorem coordinateProduct_indicator_eq {d : ℕ} {s : Set (Vec d)}
    {f : Vec d → ℝ} (hf : ∀ x ∉ s, f x = 0) : s.indicator f = f := by
  funext x
  by_cases hx : x ∈ s
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, hf x hx]

private theorem coordinateProduct_integrable {d : ℕ} {U K : Set (Vec d)}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {f : Vec d → ℝ} (hf : ContinuousOn f U) (hz : ∀ x ∉ K, f x = 0) :
    Integrable f volume := by
  have hc : Continuous f := by
    apply continuous_iff_continuousAt.2
    intro x
    by_cases hx : x ∈ U
    · exact (hf x hx).continuousAt (hU.mem_nhds hx)
    · have heq : f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hk => hx (hKU hk))]
          with y hy using hz y hy
      exact continuousAt_const.congr heq.symm
  exact hc.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset isClosed_closure (coordinateProduct_tsupport_subset hK.isClosed hz))

private theorem coordinateProduct_integrableOn_compact {d : ℕ}
    {U K : Set (Vec d)} {h : Vec d → ℝ} (hh : LocallyIntegrableOn h U volume)
    (hK : IsCompact K) (hKU : K ⊆ U) : IntegrableOn h K volume := by
  first
  | exact hh.integrableOn_isCompact hK hKU
  | exact hh.integrableOn_isCompact hKU hK
  | exact hh.integrableOn_compact_subset hK hKU
  | exact hh.integrableOn_compact_subset hKU hK
  | exact hh.integrableOn_compact hK hKU

private theorem coordinateProduct_mul_integrableOn {d : ℕ}
    {K : Set (Vec d)} (hK : IsCompact K) {g h : Vec d → ℝ}
    (hg : Continuous g) (hh : IntegrableOn h K volume) :
    IntegrableOn (fun x => g x * h x) K volume := by
  obtain ⟨C, hC⟩ := (hK.image (hg.norm)).bddAbove
  have hb (x : Vec d) (hx : x ∈ K) : ‖g x‖ ≤ C :=
    hC (mem_image_of_mem _ hx)
  refine (hh.norm.const_mul C).mono'
    (hg.aestronglyMeasurable.mul hh.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg _)

private noncomputable def coordinateProduct_coord {d : ℕ} (i : Fin d) :
    Vec d →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private theorem coordinateProduct_fderiv_continuousOn {d : ℕ}
    {U : Set (Vec d)} (hU : IsOpen U) {v : Vec d → ℝ} (hv : ContDiffOn ℝ 1 v U)
    (a : Vec d) : ContinuousOn (fun x => fderiv ℝ v x a) U := by
  have hd : ContDiffOn ℝ 0 (fderiv ℝ v) U :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hU).mp
      (show ContDiffOn ℝ (0 + 1) v U from hv)).2.2
  exact (ContinuousLinearMap.apply ℝ ℝ a).continuous.comp_continuousOn hd.continuousOn

private theorem coordinateProduct_integral_by_parts {d : ℕ}
    {U K : Set (Vec d)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {v φ : Vec d → ℝ} (hv : ContDiffOn ℝ 1 v U) (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ x ∉ K, φ x = 0) (a : Vec d) :
    let P (x : Vec d) := fderiv ℝ φ x a * v x
    let Q (x : Vec d) := φ x * fderiv ℝ v x a
    IntegrableOn P U volume ∧ IntegrableOn Q U volume ∧
      (∫ x in U, P x ∂volume) + (∫ x in U, Q x ∂volume) = 0 := by
  let P (x : Vec d) := fderiv ℝ φ x a * v x
  let Q (x : Vec d) := φ x * fderiv ℝ v x a
  let g (x : Vec d) := φ x * v x
  change IntegrableOn P U volume ∧ IntegrableOn Q U volume ∧
    (∫ x in U, P x ∂volume) + (∫ x in U, Q x ∂volume) = 0
  have hg0 : ∀ x ∉ K, g x = 0 := fun x hx => by
    dsimp only [g]
    rw [hφ0 x hx, zero_mul]
  have hg : ContDiff ℝ 1 g := by
    apply contDiff_iff_contDiffAt.2
    intro x
    by_cases hx : x ∈ U
    · exact ((hφ.of_le (by simp) : ContDiff ℝ 1 φ).contDiffAt).mul
        (hv.contDiffAt (hU.mem_nhds hx))
    · have heq : g =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun hk => hx (hKU hk))]
          with y hy using hg0 y hy
      have hc : ContDiffAt ℝ 1 (fun _ : Vec d => (0 : ℝ)) x := contDiffAt_const
      first
      | exact hc.congr_of_eventuallyEq heq
      | exact hc.congr_of_eventuallyEq heq.symm
  have hg' : ContDiff ℝ 0 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have hgI : Integrable g volume :=
    coordinateProduct_integrable hU hK hKU hg.continuous.continuousOn hg0
  have hD0 : ∀ x ∉ K, fderiv ℝ g x a = 0 := by
    intro x hx
    rw [coordinateProduct_fderiv_zero_off hK.isClosed hg0 x hx]
    rfl
  have hDI : Integrable (fun x => fderiv ℝ g x a) volume :=
    coordinateProduct_integrable hU hK hKU
      ((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp hg'.continuous).continuousOn hD0
  have hzero := integral_directional_derivative_eq_zero volume a
    (hg.differentiable one_ne_zero) hgI hDI
  have hzeroU : (∫ x in U, fderiv ℝ g x a ∂volume) = 0 := by
    rw [← integral_indicator hU.measurableSet,
      coordinateProduct_indicator_eq (fun x hx => hD0 x (fun hk => hx (hKU hk)))]
    exact hzero
  have hφ' : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hP : IntegrableOn P U volume := by
    apply Integrable.restrict
    refine coordinateProduct_integrable hU hK hKU
      (((ContinuousLinearMap.apply ℝ ℝ a).continuous.comp hφ'.continuous).continuousOn.mul
        hv.continuousOn) ?_
    intro x hx
    dsimp only [P]
    rw [coordinateProduct_fderiv_zero_off hK.isClosed hφ0 x hx]
    simp only [ContinuousLinearMap.zero_apply, zero_mul]
  have hQ : IntegrableOn Q U volume := by
    apply Integrable.restrict
    refine coordinateProduct_integrable hU hK hKU
      (hφ.continuous.continuousOn.mul (coordinateProduct_fderiv_continuousOn hU hv a)) ?_
    intro x hx
    dsimp only [Q]
    rw [hφ0 x hx, zero_mul]
  refine ⟨hP, hQ, ?_⟩
  rw [← integral_add hP hQ]
  refine (integral_congr_ae ?_).trans hzeroU
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  have hvx := (hv.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have hφx := hφ.differentiable (by simp) x
  change P x + Q x = fderiv ℝ (φ * v) x a
  rw [fderiv_mul hφx hvx]
  simp only [P, Q, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- The source of the scalar coordinate product is locally integrable on the unit ball. -/
theorem weakPoisson_coordinate_mul_source_locallyIntegrableOn {d : ℕ}
    (i : Fin d) {v h : Vec d → ℝ}
    (hv : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hh : LocallyIntegrableOn h (Metric.ball 0 1) volume) :
    LocallyIntegrableOn
      (fun x => x i * h x + 2 * fderiv ℝ v x (EuclideanSpace.basisFun (Fin d) ℝ i))
      (Metric.ball 0 1) volume := by
  let U : Set (Vec d) := Metric.ball 0 1
  let a : Vec d := EuclideanSpace.basisFun (Fin d) ℝ i
  have hU : IsOpen U := Metric.isOpen_ball
  intro x hx
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hx
  let K := Metric.closedBall x (r / 2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hKU : K ⊆ U := by
    intro y hy
    exact hrU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hy).trans_lt (by linarith)))
  have h₁ : IntegrableOn (fun y => y i * h y) K volume :=
    coordinateProduct_mul_integrableOn hK (coordinateProduct_coord i).continuous
      (coordinateProduct_integrableOn_compact hh hK hKU)
  have h₂ : IntegrableOn (fun y => fderiv ℝ v y a) K volume :=
    ((coordinateProduct_fderiv_continuousOn hU hv a).mono hKU).integrableOn_compact hK
  have hI := h₁.add (h₂.const_mul (2 : ℝ))
  have hKn : K ∈ 𝓝 x := Metric.closedBall_mem_nhds _ (by linarith)
  first
  | exact ⟨K, mem_nhdsWithin_of_mem_nhds hKn, hI⟩
  | exact ⟨K, hKn, hI.mono_measure Measure.restrict_le_self⟩
  | exact ⟨K, hKn, hI⟩

/-- Multiplication by a coordinate adds twice the corresponding first derivative
to the coordinate multiple of the weak Poisson source. -/
theorem weakPoisson_coordinate_mul {d : ℕ} (i : Fin d) {v h : Vec d → ℝ}
    (hv : ContDiffOn ℝ 1 v (Metric.ball 0 1))
    (hh : LocallyIntegrableOn h (Metric.ball 0 1) volume)
    (hweak : ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 1 →
      let a : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
      (∫ x in Metric.ball 0 1,
        (∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (a j) (a j)) * v x ∂volume) =
        ∫ x in Metric.ball 0 1, φ x * h x ∂volume) :
    ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball 0 1 →
      let a : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
      (∫ x in Metric.ball 0 1,
        (∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (a j) (a j)) * (x i * v x) ∂volume) =
        ∫ x in Metric.ball 0 1, φ x * (x i * h x + 2 * fderiv ℝ v x (a i)) ∂volume := by
  classical
  intro φ hφ hφc hφU
  let U : Set (Vec d) := Metric.ball 0 1
  let K := tsupport φ
  let a : OrthonormalBasis (Fin d) ℝ (Vec d) := EuclideanSpace.basisFun (Fin d) ℝ
  let L := coordinateProduct_coord i
  let ψ (x : Vec d) := L x * φ x
  let lap (f : Vec d → ℝ) (x : Vec d) : ℝ :=
    ∑ j : Fin d, fderiv ℝ (fderiv ℝ f) x (a j) (a j)
  let A (x : Vec d) := lap φ x * (L x * v x)
  let P (x : Vec d) := fderiv ℝ φ x (a i) * v x
  let Q (x : Vec d) := φ x * fderiv ℝ v x (a i)
  let H (x : Vec d) := φ x * (L x * h x)
  change (∫ x in U, A x ∂volume) =
    ∫ x in U, φ x * (L x * h x + 2 * fderiv ℝ v x (a i)) ∂volume
  have hU : IsOpen U := Metric.isOpen_ball
  have hK : IsCompact K := hφc
  have hφ0 (x : Vec d) (hx : x ∉ K) : φ x = 0 := by
    by_contra hn
    exact hx (subset_closure hn)
  have hψK : tsupport ψ ⊆ K :=
    coordinateProduct_tsupport_subset hK.isClosed (fun x hx => by
      dsimp only [ψ]
      rw [hφ0 x hx, mul_zero])
  have hψ : ContDiff ℝ ∞ ψ := L.contDiff.mul hφ
  have htest := hweak ψ hψ (hK.of_isClosed_subset isClosed_closure hψK) (hψK.trans hφU)
  change (∫ x in U, lap ψ x * v x ∂volume) =
    ∫ x in U, ψ x * h x ∂volume at htest
  have hL : fderiv ℝ (L : Vec d → ℝ) = fun _ => L := by
    funext x
    exact L.hasFDerivAt.fderiv
  have hL₂ (x : Vec d) : fderiv ℝ (fderiv ℝ (L : Vec d → ℝ)) x = 0 := by
    rw [hL]
    simp [fderiv_const]
  have hcoord (j : Fin d) : L (a j) = if j = i then 1 else 0 := by
    change (EuclideanSpace.basisFun (Fin d) ℝ j) i = _
    first
    | simp [EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    | simp [EuclideanSpace.basisFun, eq_comm]
  have hlap (x : Vec d) : lap ψ x = L x * lap φ x + 2 * fderiv ℝ φ x (a i) := by
    have hp := sum_secondFDeriv_mul_apply_eq_cutoff (L : Vec d → ℝ) φ
      L.contDiff (hφ.of_le (by simp)) x
    change lap ψ x = L x * lap φ x +
      2 * (∑ j : Fin d, fderiv ℝ (L : Vec d → ℝ) x (a j) * fderiv ℝ φ x (a j)) +
      φ x * lap (L : Vec d → ℝ) x at hp
    have hs : (∑ j : Fin d, L (a j) * fderiv ℝ φ x (a j)) = fderiv ℝ φ x (a i) := by
      rw [Finset.sum_eq_single i]
      · rw [hcoord i, if_pos rfl, one_mul]
      · intro j _ hji
        rw [hcoord j, if_neg hji, zero_mul]
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    have hz : lap (L : Vec d → ℝ) x = 0 := by
      dsimp only [lap]
      simp only [hL₂, ContinuousLinearMap.zero_apply, Finset.sum_const_zero]
    rw [hL, hs, hz, mul_zero, add_zero] at hp
    exact hp
  obtain ⟨hP, hQ, hibp⟩ := coordinateProduct_integral_by_parts
    hU hK hφU hv hφ hφ0 (a i)
  change IntegrableOn P U volume at hP
  change IntegrableOn Q U volume at hQ
  change (∫ x in U, P x ∂volume) + (∫ x in U, Q x ∂volume) = 0 at hibp
  have hA : IntegrableOn A U volume := by
    apply Integrable.restrict
    have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by simp)
    have hφ₁ : ContDiff ℝ 1 (fderiv ℝ φ) := hφ₂.fderiv_right (by norm_num)
    have hφ₀ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ φ)) := hφ₁.fderiv_right (by norm_num)
    have hlapc : Continuous (lap φ) := by
      apply continuous_finsetSum
      intro j _
      exact (ContinuousLinearMap.apply ℝ ℝ (a j)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] ℝ) (a j)).continuous.comp hφ₀.continuous)
    refine coordinateProduct_integrable hU hK hφU
      (hlapc.continuousOn.mul (L.continuous.continuousOn.mul hv.continuousOn)) ?_
    intro x hx
    have hz : lap φ x = 0 := by
      have hd := coordinateProduct_fderiv_zero_off hK.isClosed
        (coordinateProduct_fderiv_zero_off hK.isClosed hφ0) x hx
      dsimp only [lap]
      simp only [hd, ContinuousLinearMap.zero_apply, Finset.sum_const_zero]
    dsimp only [A]
    rw [hz, zero_mul]
  have hH : IntegrableOn H U volume := by
    have hHK : IntegrableOn H K volume := by
      have hc : Continuous (fun x => φ x * L x) := hφ.continuous.mul L.continuous
      simpa only [H, mul_assoc] using coordinateProduct_mul_integrableOn hK hc
        (coordinateProduct_integrableOn_compact hh hK hφU)
    have hHz : K.indicator H = H :=
      coordinateProduct_indicator_eq (fun x hx => by dsimp only [H]; rw [hφ0 x hx, zero_mul])
    have hHg : Integrable H volume := by
      rw [← hHz]
      exact (integrable_indicator_iff hK.isClosed.measurableSet).2 hHK
    exact hHg.restrict
  have hleft (x : Vec d) : lap ψ x * v x = A x + 2 * P x := by
    rw [hlap x]
    dsimp only [A, P]
    ring
  have hright (x : Vec d) : ψ x * h x = H x := by
    dsimp only [ψ, H]
    ring
  simp_rw [hleft, hright] at htest
  rw [integral_add hA (hP.const_mul 2), integral_const_mul] at htest
  have hsource (x : Vec d) :
      φ x * (L x * h x + 2 * fderiv ℝ v x (a i)) = H x + 2 * Q x := by
    dsimp only [H, Q]
    ring
  simp_rw [hsource]
  rw [integral_add hH (hQ.const_mul 2), integral_const_mul]
  linarith only [htest, hibp]

end Schauder
