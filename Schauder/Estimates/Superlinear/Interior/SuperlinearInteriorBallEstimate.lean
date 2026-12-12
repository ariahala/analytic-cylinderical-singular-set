import Schauder.Estimates.Superlinear.Interior.SuperlinearFrozenFamily
import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorLocalization
import Schauder.Estimates.Superlinear.Interior.SuperlinearInteriorCutoff

/-! A uniform localized estimate before lower-order interpolation. -/

namespace Schauder

open Set Metric TauCeti BoundedContinuousFunction
open scoped ContDiff Gradient Laplacian NNReal ENNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem exists_radius_freezing {α : ℝ≥0} (hα : α < 1) (C L : ℝ≥0) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ 2 * ρ ≤ 1 ∧
      ∀ r : ℝ≥0, r ≤ ρ → (2 * (L * (2 * r) ^ (1 - (α : ℝ)))) * C ≤ 1 / 2 := by
  have hα' : (α : ℝ) < 1 := by exact_mod_cast hα
  let p : ℝ := 1 - (α : ℝ)
  have hp : 0 < p := sub_pos.mpr hα'
  let k : ℝ := 4 * (L : ℝ) * (C : ℝ) + 1
  have hk : 0 < k := by dsimp [k]; positivity
  let t : ℝ := min 1 (k⁻¹ ^ p⁻¹)
  have ht : 0 < t := by dsimp [t]; positivity
  let ρ : ℝ≥0 := ⟨t / 2, by positivity⟩
  refine ⟨ρ, by exact_mod_cast half_pos ht, ?_, fun r hr => ?_⟩
  · have ht₁ : t ≤ 1 := min_le_left _ _
    exact_mod_cast (show (2 : ℝ) * (t / 2) ≤ 1 by linarith)
  have hscale : (2 : ℝ) * r ≤ k⁻¹ ^ p⁻¹ := by
    have hrt : (r : ℝ) ≤ t / 2 := by exact_mod_cast hr
    have := min_le_right 1 (k⁻¹ ^ p⁻¹)
    linarith
  have hpow := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ 2 * r) hscale hp.le
  rw [← Real.rpow_mul (inv_nonneg.mpr hk.le), inv_mul_cancel₀ hp.ne', Real.rpow_one] at hpow
  change (2 * (L * (2 * r) ^ p)) * C ≤ 1 / 2
  rw [← NNReal.coe_le_coe]
  push_cast
  have hLC : (0 : ℝ) ≤ 2 * (L : ℝ) * C := by positivity
  calc
    _ = (2 * (L : ℝ) * C) * (2 * r) ^ p := by ring
    _ ≤ (2 * (L : ℝ) * C) * k⁻¹ := mul_le_mul_of_nonneg_left hpow hLC
    _ ≤ _ := by
      rw [← div_eq_mul_inv, div_le_iff₀ hk]
      dsimp [k]
      linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem superlinearFrozenTerm_congr_nhds {m : ℕ} (term : SuperlinearResolventTerm V)
    (eigen : Fin m → ℝ) {u v : V → AngularModes m} {x : V}
    (h : u =ᶠ[nhds x] v) :
    superlinearFrozenTerm term eigen u x = superlinearFrozenTerm term eigen v x := by
  have hd := h.fderiv (𝕜 := ℝ)
  cases term with
  | value | angular => simp only [superlinearFrozenTerm, h.eq_of_nhds]
  | deriv | angularDeriv => simp only [superlinearFrozenTerm, h.fderiv_eq (𝕜 := ℝ)]
  | second d w =>
    have hh : (fun y => fderiv ℝ u y w) =ᶠ[nhds x] fun y => fderiv ℝ v y w :=
      hd.mono fun y hy => congrFun (congrArg DFunLike.coe hy) w
    simp only [superlinearFrozenTerm, hh.fderiv_eq (𝕜 := ℝ)]

/-- Cut off a solution on a small ball, freeze its angular coefficient at the centre,
and absorb the freezing error into the whole-space Fourier estimate. -/
theorem exists_superlinear_interior_ball_estimate {ι κ : Type*} [Fintype ι] [Fintype κ]
    (φ : ContDiffBump (0 : V)) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V)
    {aMin : ℝ≥0} (haMin : 0 < aMin) (L B : ℝ≥0) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ 2 * ρ ≤ 1 ∧ ∃ C : ℝ≥0, 0 < C ∧
      ∀ {m : ℕ} (eigen : Fin m → ℝ), (∀ i, 0 ≤ eigen i) →
        ∀ (x : V) {r : ℝ≥0}, 0 < r → r ≤ ρ →
        ∀ {u g : V → AngularModes m} {a b : V → ℝ} {U G : ℝ≥0},
          (aMin : ℝ) ≤ a x → LipschitzOnWith L a (ball x r) →
          HolderBoundOn α (ball x r) b B →
          ContDiffOn ℝ 2 u (ball x r) →
          HolderBoundOn α (ball x r) u U → HolderBoundOn α (ball x r) (fderiv ℝ u) U →
          HolderBoundOn α (ball x r) g G →
          (∀ y ∈ ball x r, Δ u y + b y • fderiv ℝ u y (e i₀) -
            a y • angularScale eigen (u y) = g y) →
          ∀ k, HolderBoundOn α (ball x ((r : ℝ) / 2))
            (superlinearFrozenTerm (terms k) eigen u) ((C / r ^ 3) * (U + G)) := by
  let extendedTerms : Option κ → SuperlinearResolventTerm V
    | none => .angular
    | some k => terms k
  obtain ⟨C, hC, hFourier⟩ :=
    exists_uniform_superlinear_frozen_family_bound φ hα0 hα1 e extendedTerms haMin
  obtain ⟨ρ, hρ, hρ₁, hρC⟩ := exists_radius_freezing hα1 C L
  obtain ⟨C₀, hcut⟩ := exists_superlinearInterior_cutoff (V := V) α hα1.le
  let C₁ := 2 * C * (8 + 4 * B) * (C₀ + 1)
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  refine ⟨ρ, hρ, hρ₁, C₁, by dsimp [C₁]; positivity, ?_⟩
  intro m eigen heigen x r hr hrρ u g a b U G ha0 ha hb hu hU hD hG heq k
  have hr₂ : 2 * r ≤ 1 := (mul_le_mul_of_nonneg_left hrρ zero_le).trans hρ₁
  have hr₁ : r ≤ 1 := (le_mul_of_one_le_left (zero_le : 0 ≤ r) (by norm_num)).trans hr₂
  obtain ⟨ζ, hζsmooth, _, hζone, hζsupp, hζnorm, hζH, hgradH, hΔH⟩ := hcut x hr hr₁
  let Z := (C₀ + 1) / r ^ 3
  have hZ : C₀ / r ^ 3 ≤ Z := by
    exact div_le_div_of_nonneg_right (le_add_right le_rfl) zero_le
  have hζ : HolderBoundOn α univ ζ Z :=
    (show HolderBoundOn α univ ζ (C₀ / r ^ 3) from
      ⟨fun y _ => (hζnorm y).1, hζH.holderOnWith univ⟩).mono hZ
  have hζgrad : HolderBoundOn α univ (∇ ζ) Z :=
    (show HolderBoundOn α univ (∇ ζ) (C₀ / r ^ 3) from
      ⟨fun y _ => (hζnorm y).2.1, hgradH.holderOnWith univ⟩).mono hZ
  have hζΔ : HolderBoundOn α univ (Δ ζ) Z :=
    (show HolderBoundOn α univ (Δ ζ) (C₀ / r ^ 3) from
      ⟨fun y _ => (hζnorm y).2.2, hΔH.holderOnWith univ⟩).mono hZ
  have hz0 (y : V) (hy : y ∉ ball x (r : ℝ)) : ζ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hζsupp h))
  have hgrad0 (y : V) (hy : y ∉ ball x (r : ℝ)) : ∇ ζ y = 0 :=
    gradient_of_notMem_tsupport (fun h => hy (hζsupp h))
  have hΔ0 (y : V) (hy : y ∉ ball x (r : ℝ)) : Δ ζ y = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hy (hζsupp (tsupport_laplacian_subset ζ h)))
  let v : V → AngularModes m := fun y => ζ y • u y
  have hV : HolderBoundOn α univ v (2 * Z * U) := holderBoundOn_cutoff_smul hζ hU hz0
  have hζ2 : ContDiff ℝ 2 ζ := hζsmooth.of_le (by simp)
  have hv : ContDiff ℝ 2 v := hu.contDiff_smul_of_tsupport_subset isOpen_ball hζ2.contDiffOn hζsupp
  have hvc : HasCompactSupport v := by
    apply isCompact_of_isClosed_isBounded isClosed_closure
    exact isBounded_ball.subset ((tsupport_smul_subset_left ζ u).trans hζsupp)
  let A := (angularScale eigen).restrictScalars ℝ
  have ha₀ : 0 < a x := lt_of_lt_of_le (by exact_mod_cast haMin) ha0
  let a₀ : ℝ≥0 := ⟨a x, ha₀.le⟩
  have hamin : aMin ≤ a₀ := by exact_mod_cast ha0
  let source : V → AngularModes m := fun y => v y + (a₀ : ℝ) • A (v y) - Δ v y
  let remainder : V → AngularModes m := fun y =>
    v y - ζ y • g y + ζ y • (b y • fderiv ℝ u y (e i₀))
      - (2 : ℝ) • fderiv ℝ u y (∇ ζ y) - (Δ ζ y) • u y
  have hsource (y : V) : source y = remainder y + (a x - a y) • A (v y) := by
    have h := superlinear_frozen_source_cutoff_eq isOpen_ball A (e i₀) (a x)
      hu hζ2 hζsupp heq y
    change source y = _ at h
    rw [h]
    dsimp only [remainder, v]
    abel
  have hDir : HolderBoundOn α (ball x r) (fun y => fderiv ℝ u y (e i₀)) U := by
    let ev := ContinuousLinearMap.apply ℝ (AngularModes m) (e i₀)
    have hev : ‖ev‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun T => ?_)
      simpa [ev, e.orthonormal.norm_eq_one i₀] using T.le_opNorm (e i₀)
    refine (hD.clm ev).mono ?_
    have hEv : ‖ev‖₊ ≤ 1 := by exact_mod_cast hev
    exact (mul_le_mul_of_nonneg_right hEv (show 0 ≤ U from zero_le)).trans_eq (one_mul U)
  have hDrift := holderBoundOn_cutoff_smul hζ (hb.smul hDir) hz0
  have hGD : HolderBoundOn α univ (fun y => (2 : ℝ) • fderiv ℝ u y (∇ ζ y)) (2 * (2 * U * Z)) := by
    simpa using (holderBoundOn_cutoff_apply hD hζgrad hgrad0).const_smul 2
  let R := Z * ((8 + 4 * B) * (U + G))
  have hR : HolderBoundOn α univ remainder R := by
    refine ((((hV.sub (holderBoundOn_cutoff_smul hζ hG hz0)).add hDrift).sub hGD).sub
      (holderBoundOn_cutoff_smul hζΔ hU hΔ0)).mono ?_
    calc
      _ = Z * ((8 + 4 * B) * U + 2 * G) := by ring
      _ ≤ R := by
        dsimp only [R]
        apply mul_le_mul_of_nonneg_left _ zero_le
        rw [mul_add]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          ((by norm_num : (2 : ℝ≥0) ≤ 8).trans (le_add_right le_rfl)) zero_le)
  have hcoef := holderBoundOn_coefficient_variation hα1.le hr hr₂ ha
  let E := 2 * (L * (2 * r) ^ (1 - (α : ℝ)))
  have hAv0 (y : V) (hy : y ∉ ball x (r : ℝ)) : A (v y) = 0 := by
    simp [v, hz0 y hy]
  have hsrc {K : ℝ≥0} (hAv : HolderBoundOn α univ (fun y => A (v y)) K) :
      HolderBoundOn α univ source (R + E * K) :=
    (hR.add (holderBoundOn_smul_of_eq_zero hcoef hAv hAv0)).congr (fun y _ => (hsource y).symm)
  let Q := (eHolderBoundOn α univ source).toNNReal
  have hQ : HolderBoundOn α univ source Q :=
    holderBoundOn_toNNReal_eHolderBoundOn (hsrc (hV.clm A))
  let vBC : V →ᵇ AngularModes m := ofNormedAddCommGroup v hv.continuous (2 * Z * U)
    (fun y => hV.norm_le y (mem_univ _))
  let fBC : V →ᵇ AngularModes m := ofNormedAddCommGroup source
    ((holderOnWith_univ.mp hQ.holder).continuous hα0) Q (fun y => hQ.norm_le y (mem_univ _))
  have hterms : ∀ j, HolderBoundOn α univ
      (superlinearFrozenTerm (extendedTerms j) eigen v) (C * Q) :=
    hFourier hamin eigen heigen vBC hv hvc fBC (fun _ => rfl) hQ
  have hAv : HolderBoundOn α univ (fun y => A (v y)) (C * Q) := hterms none
  have hQle : Q ≤ R + E * (C * Q) := by
    have hh := (hsrc hAv).eHolderBoundOn_le
    exact ENNReal.toNNReal_mono ENNReal.coe_ne_top hh
  have hEC : E * C ≤ 1 / 2 := hρC r hrρ
  have hhalf : E * (C * Q) ≤ 1 / 2 * Q := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hEC zero_le
  have habs : Q ≤ 2 * R := by
    have hle := hQle.trans (add_le_add le_rfl hhalf)
    have hle' : (Q : ℝ) ≤ R + 1 / 2 * (Q : ℝ) := by exact_mod_cast hle
    exact_mod_cast (show (Q : ℝ) ≤ 2 * (R : ℝ) by linarith)
  refine (((hterms (some k)).mono ?_).mono_set (subset_univ _)).congr fun y hy => ?_
  · calc
      _ ≤ C * (2 * R) := mul_le_mul_of_nonneg_left habs zero_le
      _ = _ := by simp only [C₁, R, Z, div_eq_mul_inv]; ring
  · apply superlinearFrozenTerm_congr_nhds
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    change ζ z • u z = u z
    rw [hζone hz]
    exact one_smul ℝ (u z)

end

end Schauder
