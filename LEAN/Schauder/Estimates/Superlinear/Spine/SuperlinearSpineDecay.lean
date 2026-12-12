import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineBarrier
import Schauder.Estimates.Superlinear.Spine.SuperlinearTentCalculus

/-! The zero-trace pointwise bound with the weaker, radius-weighted anchor. -/

namespace Schauder

open Filter Set TauCeti InnerProductSpace
open scoped ContDiff Laplacian InnerProductSpace RealInnerProductSpace Topology

noncomputable section

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The positive unit cylinder aligned along a unit radial direction. -/
def superlinearUnitCylinder (e : V) : Set V :=
  {x | 0 < superlinearRadius e x ∧ superlinearRadius e x < 1 ∧ 0 < superlinearTentHeight e x}

private def truncatedTent (e : V) (ε c : ℝ) : Set V :=
  {x | ε ≤ superlinearRadius e x ∧ superlinearRadius e x ≤ c * superlinearTentHeight e x}

private theorem isClosed_truncatedTent (e : V) (ε c : ℝ) : IsClosed (truncatedTent e ε c) :=
  (isClosed_le continuous_const (contDiff_superlinearRadius e (m := 0)).continuous).inter
    (isClosed_le (contDiff_superlinearRadius e (m := 0)).continuous
      ((contDiff_superlinearTentHeight e (m := 0)).continuous.const_mul c))

private theorem superlinearTentHeight_le_one (e x : V) : superlinearTentHeight e x ≤ 1 :=
  sub_le_self _ (sq_nonneg _)

private theorem truncatedTent_subset_unitCylinder {e : V} {ε c : ℝ} (hε : 0 < ε)
    (hc : 0 < c) (hc₁ : c < 1) :
    truncatedTent e ε c ⊆ superlinearUnitCylinder e := by
  intro x hx
  have hr := hε.trans_le hx.1
  have hd := pos_of_mul_pos_right (hr.trans_le hx.2) hc.le
  exact ⟨hr, (hx.2.trans (mul_le_of_le_one_right hc.le (superlinearTentHeight_le_one _ _))).trans_lt hc₁, hd⟩

private theorem isCompact_truncatedTent {e : V} (he : ‖e‖ = 1) {ε c : ℝ}
    (hε : 0 < ε) (hc : 0 < c) (hc₁ : c < 1) : IsCompact (truncatedTent e ε c) := by
  refine (isCompact_closedBall (0 : V) 2).of_isClosed_subset (isClosed_truncatedTent e ε c) ?_
  intro x hx
  obtain ⟨hr, hr₁, hd⟩ := truncatedTent_subset_unitCylinder hε hc hc₁ hx
  have hnorm : ‖x - superlinearRadius e x • e‖ ≤ 1 := by
    change 0 < 1 - ‖x - superlinearRadius e x • e‖ ^ 2 at hd
    nlinarith [norm_nonneg (x - superlinearRadius e x • e)]
  rw [Metric.mem_closedBall, dist_zero_right]
  calc
    ‖x‖ ≤ ‖x - superlinearRadius e x • e‖ + ‖superlinearRadius e x • e‖ :=
      by simpa only [sub_add_cancel] using
      norm_add_le (x - superlinearRadius e x • e) (superlinearRadius e x • e)
    _ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, he, mul_one]
      linarith only [hnorm, hr₁]

private theorem eq_on_frontier_truncatedTent {e x : V} {ε c : ℝ}
    (hx : x ∈ frontier (truncatedTent e ε c)) :
    superlinearRadius e x = ε ∨ superlinearRadius e x = c * superlinearTentHeight e x := by
  have hK : x ∈ truncatedTent e ε c := by
    simpa only [(isClosed_truncatedTent e ε c).closure_eq] using hx.1
  by_contra! hn
  have hr : Continuous (superlinearRadius e) := (contDiff_superlinearRadius e (m := 0)).continuous
  have hd : Continuous (fun y => c * superlinearTentHeight e y) :=
    (contDiff_superlinearTentHeight e (m := 0)).continuous.const_mul c
  have hnhds : {y | ε < superlinearRadius e y} ∩
      {y | superlinearRadius e y < c * superlinearTentHeight e y} ∈ 𝓝 x :=
    ((isOpen_lt continuous_const hr).inter (isOpen_lt hr hd)).mem_nhds
      ⟨lt_of_le_of_ne hK.1 (Ne.symm hn.1), lt_of_le_of_ne hK.2 hn.2⟩
  exact hx.2 (mem_interior_iff_mem_nhds.mpr
    (mem_of_superset hnhds (fun _ hy => ⟨hy.1.le, hy.2.le⟩)))

private theorem superlinearRadialOperator_linear_combination {x e : V}
    {u w : V → ℝ} (hu : ContDiffAt ℝ 2 u x) (hw : ContDiffAt ℝ 2 w x)
    (a b η k : ℝ) :
    superlinearRadialOperator k e (fun y => a * u y + b * w y + η) x =
      a * superlinearRadialOperator k e u x + b * superlinearRadialOperator k e w x := by
  have ha : ContDiffAt ℝ 2 (a • u) x := hu.const_smul a
  have hb : ContDiffAt ℝ 2 (b • w) x := hw.const_smul b
  have h₁ : (fun y => a * u y + b * w y + η) = a • u + b • w + fun _ => η := rfl
  have hab : ContDiffAt ℝ 2 (a • u + b • w) x := ha.add hb
  have hΔ : Δ (a • u + b • w) x = Δ (a • u) x + Δ (b • w) x := ha.laplacian_add hb
  rw [superlinearRadialOperator, h₁,
    hab.laplacian_add (contDiffAt_const (c := η)), hΔ,
    laplacian_smul a hu, laplacian_smul b hw, laplacian_const,
    show fderiv ℝ (a • u + b • w + fun _ => η) x = fderiv ℝ (a • u + b • w) x from
      fderiv_add_const η, fderiv_add (ha.differentiableAt (by norm_num)) (hb.differentiableAt (by norm_num)),
    fderiv_const_smul (hu.differentiableAt (by norm_num)), fderiv_const_smul (hw.differentiableAt (by norm_num))]
  simp only [Pi.zero_apply, add_zero, smul_eq_mul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, superlinearRadialOperator]
  ring

private theorem radius_mul_superlinearTentBarrier_of_eq {α c : ℝ} {e x : V}
    (hc : 0 < c) (hd : 0 < superlinearTentHeight e x)
    (hr : superlinearRadius e x = c * superlinearTentHeight e x) :
    superlinearRadius e x * superlinearTentBarrier α e x = c ^ (1 + α) := by
  unfold superlinearTentBarrier
  rw [← mul_assoc]
  nth_rw 1 [← Real.rpow_one (superlinearRadius e x)]
  rw [
    ← Real.rpow_add (show 0 < superlinearRadius e x by rw [hr]; exact mul_pos hc hd),
    hr, Real.mul_rpow hc.le hd.le,
    show -1 - α = -(1 + α) by ring, Real.rpow_neg hd.le]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hd (1 + α))]

/-- On a tent next to the spine, a zero-trace forcing gives a pointwise
decay bound. The auxiliary boundedness of the solution only enters the
comparison on the lower face, where it disappears in the limit. -/
theorem exists_superlinear_tent_decay {k γ α gap : ℝ} (hk : 0 ≤ k)
    (hα : 0 ≤ α) (hαγ : α < γ) (hgap : gap = γ * (γ + k)) :
    ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 0 ≤ C ∧ ∀ {e : V}, ‖e‖ = 1 →
      ∀ {q f Aq : V → E} {M Mb : ℝ}, 0 ≤ M → 0 ≤ Mb →
      (∀ x ∈ superlinearUnitCylinder e, ContDiffAt ℝ 2 q x) →
      (∀ x ∈ superlinearUnitCylinder e, ‖q x‖ ≤ Mb) →
      (∀ x ∈ superlinearUnitCylinder e, superlinearRadius e x * ‖q x‖ ≤ M) →
      (∀ x ∈ superlinearUnitCylinder e, ‖f x‖ ≤ M * superlinearRadius e x ^ α) →
      (∀ x ∈ superlinearUnitCylinder e, gap * ‖q x‖ ^ 2 ≤ ⟪q x, Aq x⟫_ℝ) →
      (∀ x ∈ superlinearUnitCylinder e,
        superlinearRadius e x ^ 2 • Δ q x +
          fderiv ℝ q x (((k + 1) * superlinearRadius e x) • e) = f x + Aq x) →
      ∀ x ∈ superlinearUnitCylinder e, superlinearRadius e x ≤ c * superlinearTentHeight e x →
        ‖q x‖ ≤ C * M * superlinearTentBarrier α e x := by
  let δ := gap - α * (α + k)
  have hγ : 0 < γ := hα.trans_lt hαγ
  have hgap₀ : 0 < gap := by
    rw [hgap]
    exact mul_pos hγ (add_pos_of_pos_of_nonneg hγ hk)
  have hδ : 0 < δ := by
    dsimp only [δ]
    rw [hgap, ← show (γ - α) * (γ + α + k) = γ * (γ + k) - α * (α + k) by ring]
    exact mul_pos (sub_pos.mpr hαγ) (by positivity)
  obtain ⟨D, hD, hdo⟩ := exists_superlinearTentBarrier_constant (V := V) α hα
  let c := min (1 / 2 : ℝ) (Real.sqrt (δ / (2 * (D + 1))))
  have hden : 0 < 2 * (D + 1) := by positivity
  have hc : 0 < c := lt_min (by norm_num) (Real.sqrt_pos.mpr (div_pos hδ hden))
  have hc₁ : c < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hcD : D * c ^ 2 ≤ δ / 2 := by
    have hsq := pow_le_pow_left₀ hc.le (min_le_right (1 / 2 : ℝ) (Real.sqrt (δ / (2 * (D + 1))))) 2
    rw [Real.sq_sqrt (div_nonneg hδ.le hden.le)] at hsq
    calc
      _ ≤ (D + 1) * c ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (D + 1) * (δ / (2 * (D + 1))) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by field_simp
  let C := max (2 / δ) (c ^ (-(1 + α)))
  have hC : 0 ≤ C := (div_nonneg (by norm_num) hδ.le).trans (le_max_left _ _)
  refine ⟨c, C, hc, hc₁, hC, ?_⟩
  intro e he q f Aq M Mb hM hMb hq hbounded hanchor hforce hangle heq x hx hxt
  let r := superlinearRadius e
  let d := superlinearTentHeight e
  let P := superlinearTentBarrier α e
  let H := fun y => r y ^ (-(k + γ))
  have hCδ : 1 ≤ C * (δ / 2) := by
    calc
      1 = (2 / δ) * (δ / 2) := by field_simp
      _ ≤ C * (δ / 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hCc : 1 ≤ C * c ^ (1 + α) := by
    calc
      1 = c ^ (-(1 + α)) * c ^ (1 + α) := by
        rw [Real.rpow_neg hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne']
      _ ≤ C * c ^ (1 + α) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hc.le _)
  have hm (ε : ℝ) (hε : 0 < ε) (hεx : ε ≤ r x) :
      ‖q x‖ ≤ C * M * P x + (Mb * ε ^ (k + γ)) * H x := by
    apply le_of_forall_pos_le_add
    intro η hη
    let K := truncatedTent e ε c
    let B := Mb * ε ^ (k + γ)
    let w := fun y => C * M * P y + B * H y + η
    have hB : 0 ≤ B := mul_nonneg hMb (Real.rpow_nonneg hε.le _)
    have hK := isCompact_truncatedTent he hε hc hc₁
    have hKU : K ⊆ superlinearUnitCylinder e := truncatedTent_subset_unitCylinder hε hc hc₁
    have hP (y : V) (hy : y ∈ K) : ContDiffAt ℝ 2 P y :=
      contDiffAt_superlinearTentBarrier (hKU hy).1 (hKU hy).2.2
    have hH (y : V) (hy : y ∈ K) : ContDiffAt ℝ 2 H y := by
      have hrC : ContDiffAt ℝ 2 r y := (contDiff_superlinearRadius e).contDiffAt
      exact hrC.rpow_const_of_ne (hKU hy).1.ne'
    have hw (y : V) (hy : y ∈ K) : ContDiffAt ℝ 2 w y :=
      (((hP y hy).const_smul (C * M)).add ((hH y hy).const_smul B)).add contDiffAt_const
    have hPpos (y : V) (hy : y ∈ K) : 0 < P y :=
      mul_pos (Real.rpow_pos_of_pos (hKU hy).1 _) (Real.rpow_pos_of_pos (hKU hy).2.2 _)
    have hBpos (y : V) (hy : y ∈ K) : 0 ≤ B * H y :=
      mul_nonneg hB (Real.rpow_nonneg (hKU hy).1.le _)
    have hop (y : V) (hy : y ∈ K) :
        superlinearRadialOperator k e w y - gap * w y ≤ -‖f y‖ - gap * η := by
      have hyU := hKU hy
      have hratio : r y / d y ≤ c := (div_le_iff₀ hyU.2.2).mpr hy.2
      have hD' : D * (r y / d y) ^ 2 ≤ δ / 2 :=
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (div_nonneg hyU.1.le hyU.2.2.le) hratio _) hD).trans hcD
      have hpop : superlinearRadialOperator k e P y - gap * P y ≤ -(δ / 2) * P y := by
        refine (hdo he hyU.1 hyU.2.2 k gap).trans ?_
        apply mul_le_mul_of_nonneg_right _ (hPpos y hy).le
        dsimp only [δ] at hD' ⊢
        linarith only [hD']
      have hrP : r y ^ α ≤ P y := by
        have hd' : d y ^ (1 + α) ≤ 1 :=
          Real.rpow_le_one hyU.2.2.le (superlinearTentHeight_le_one e y) (by positivity)
        unfold P superlinearTentBarrier
        rw [show -1 - α = -(1 + α) by ring, Real.rpow_neg hyU.2.2.le]
        exact le_mul_of_one_le_right (Real.rpow_nonneg hyU.1.le _)
          ((one_le_inv₀ (Real.rpow_pos_of_pos hyU.2.2 _)).mpr hd')
      have hCforce : ‖f y‖ ≤ C * M * (δ / 2) * P y := by
        calc
          _ ≤ M * r y ^ α := hforce y hyU
          _ ≤ M * P y := mul_le_mul_of_nonneg_left hrP hM
          _ ≤ (C * (δ / 2)) * (M * P y) :=
            le_mul_of_one_le_left (mul_nonneg hM (hPpos y hy).le) hCδ
          _ = _ := by ring
      have hLw := superlinearRadialOperator_linear_combination (e := e) (hP y hy) (hH y hy) (C*M) B η k
      change superlinearRadialOperator k e w y = _ at hLw
      have hLH := superlinearRadialOperator_indicial he hyU.1 hgap
      change superlinearRadialOperator k e H y = gap * H y at hLH
      rw [hLw, hLH]
      change C * M * superlinearRadialOperator k e P y + B * (gap * H y) -
        gap * (C * M * P y + B * H y + η) ≤ _
      linarith only [mul_le_mul_of_nonneg_left hpop (mul_nonneg hC hM), hCforce]
    have hbd (y : V) (hy : y ∈ frontier K) : ‖q y‖ + η ≤ w y := by
      have hyK : y ∈ K := by
        simpa only [K, (isClosed_truncatedTent e ε c).closure_eq] using hy.1
      have hyU := hKU hyK
      obtain hface | hface := eq_on_frontier_truncatedTent hy
      · have heqH : B * H y = Mb := by
          change (Mb * ε ^ (k + γ)) * r y ^ (-(k + γ)) = Mb
          have hface' : r y = ε := hface
          rw [hface', Real.rpow_neg hε.le, mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hε _).ne', mul_one]
        change ‖q y‖ + η ≤ C * M * P y + B * H y + η
        rw [heqH]
        linarith only [hbounded y hyU, mul_nonneg (mul_nonneg hC hM) (hPpos y hyK).le]
      · have heqP : r y * P y = c ^ (1 + α) :=
          radius_mul_superlinearTentBarrier_of_eq hc hyU.2.2 hface
        have hpbound : ‖q y‖ ≤ C * M * P y := by
          apply le_of_mul_le_mul_left _ hyU.1
          calc
            _ ≤ M := hanchor y hyU
            _ ≤ (C * c ^ (1 + α)) * M := le_mul_of_one_le_left hM hCc
            _ = _ := by rw [← heqP]; ring
        change ‖q y‖ + η ≤ C * M * P y + B * H y + η
        linarith only [hpbound, hBpos y hyK]
    have hmax := superlinearRegularizedNorm_le_barrier hK
      (q := q) (f := f) (Aq := Aq) (a := fun y => r y ^ 2) (w := w)
      (v := fun y => ((k + 1) * r y) • e) hη hgap₀
      (fun y hy => hq y (hKU hy)) hw (fun y _ => sq_nonneg (r y))
      (fun y hy => hangle y (hKU hy))
      (fun y hy => heq y (hKU hy)) (fun y hy => hop y hy) hbd
      x ⟨hεx, hxt⟩
    exact (norm_le_superlinearRegularizedNorm η q x).trans hmax
  have hpow : 0 < k + γ := add_pos_of_nonneg_of_pos hk hγ
  have hlim : Tendsto (fun ε : ℝ => C * M * P x + (Mb * ε ^ (k + γ)) * H x)
      (𝓝[>] (0 : ℝ)) (𝓝 (C * M * P x)) := by
    have hz : Tendsto (fun ε : ℝ => ε ^ (k + γ)) (𝓝 0) (𝓝 (0 ^ (k + γ))) :=
      (Real.continuous_rpow_const hpow.le).continuousAt.tendsto
    have h : Tendsto (fun ε : ℝ => ε ^ (k + γ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 ^ (k + γ))) :=
      hz.mono_left nhdsWithin_le_nhds
    simpa only [Real.zero_rpow hpow.ne', mul_zero, zero_mul, add_zero] using
      tendsto_const_nhds.add ((h.const_mul Mb).mul_const (H x))
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hx.1)] with ε hε hεx
  exact hm ε hε hεx.le

/-- The tent comparison and the original anchor give uniform radial decay
on each smaller concentric cylinder. -/
theorem exists_superlinear_zero_trace_decay {k γ α gap R : ℝ} (hk : 0 ≤ k)
    (hα : 0 ≤ α) (hαγ : α < γ) (hgap : gap = γ * (γ + k)) (hR : 0 ≤ R) (hR₁ : R < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {e : V}, ‖e‖ = 1 →
      ∀ {q f Aq : V → E} {M Mb : ℝ}, 0 ≤ M → 0 ≤ Mb →
      (∀ x ∈ superlinearUnitCylinder e, ContDiffAt ℝ 2 q x) →
      (∀ x ∈ superlinearUnitCylinder e, ‖q x‖ ≤ Mb) →
      (∀ x ∈ superlinearUnitCylinder e, superlinearRadius e x * ‖q x‖ ≤ M) →
      (∀ x ∈ superlinearUnitCylinder e, ‖f x‖ ≤ M * superlinearRadius e x ^ α) →
      (∀ x ∈ superlinearUnitCylinder e, gap * ‖q x‖ ^ 2 ≤ ⟪q x, Aq x⟫_ℝ) →
      (∀ x ∈ superlinearUnitCylinder e,
        superlinearRadius e x ^ 2 • Δ q x +
          fderiv ℝ q x (((k + 1) * superlinearRadius e x) • e) = f x + Aq x) →
      ∀ x ∈ superlinearUnitCylinder e, ‖x - superlinearRadius e x • e‖ ≤ R →
        ‖q x‖ ≤ C * M * superlinearRadius e x ^ α := by
  obtain ⟨c, D, hc, _, hD, ht⟩ :=
    exists_superlinear_tent_decay (V := V) (E := E) hk hα hαγ hgap
  let d₀ := 1 - R ^ 2
  have hd₀ : 0 < d₀ := by
    dsimp only [d₀]
    nlinarith only [mul_pos (sub_pos.mpr hR₁) (show 0 < 1 + R by positivity)]
  let C := max (D * d₀ ^ (-(1 + α))) ((c * d₀) ^ (-(1 + α)))
  refine ⟨C, (Real.rpow_nonneg (mul_pos hc hd₀).le _).trans (le_max_right _ _), ?_⟩
  intro e he q f Aq M Mb hM hMb hq hb ha hf hg heq x hx hxR
  let r := superlinearRadius e x
  let d := superlinearTentHeight e x
  have hd : d₀ ≤ d := sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hxR _) _
  have hrα : 0 ≤ r ^ α := Real.rpow_nonneg hx.1.le _
  by_cases ht₀ : r ≤ c * d
  · have hP : d ^ (-(1 + α)) ≤ d₀ ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_nonpos hd₀ hd (by linarith)
    have hh := ht he hM hMb hq hb ha hf hg heq x hx ht₀
    change ‖q x‖ ≤ D * M * (r ^ α * d ^ (-1 - α)) at hh
    rw [show (-1 - α) = -(1 + α) by ring] at hh
    calc
      _ ≤ D * M * (r ^ α * d ^ (-(1 + α))) := hh
      _ ≤ D * M * (r ^ α * d₀ ^ (-(1 + α))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hP hrα) (mul_nonneg hD hM)
      _ = (D * d₀ ^ (-(1 + α))) * M * r ^ α := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM) hrα
  · have hrd : c * d₀ ≤ r := (mul_le_mul_of_nonneg_left hd hc.le).trans (le_of_not_ge ht₀)
    have hrc : r ^ (-(1 + α)) ≤ (c * d₀) ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hc hd₀) hrd (by linarith)
    have hrp : r * (r ^ (-(1 + α)) * M * r ^ α) = M := by
      calc
        r * (r ^ (-(1 + α)) * M * r ^ α) =
            M * ((r ^ (1 : ℝ) * r ^ α) * r ^ (-(1 + α))) := by rw [Real.rpow_one]; ring
        _ = M := by
          rw [← Real.rpow_add hx.1, ← Real.rpow_add hx.1, add_neg_cancel, Real.rpow_zero, mul_one]
    calc
      ‖q x‖ ≤ r ^ (-(1 + α)) * M * r ^ α :=
        le_of_mul_le_mul_left ((ha x hx).trans_eq hrp.symm) hx.1
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hrc.trans (le_max_right _ _)) hM) hrα

end

end Schauder
