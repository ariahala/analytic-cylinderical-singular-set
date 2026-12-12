import Schauder.Analyticity.ProjectedSystem.StationarySystem.SimonLowPhysicalBalanceDilation

/-! # Spinal dilation of the physical high-mode Euler balance -/

namespace Schauder.Analyticity

open MeasureTheory

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private fderiv_spineRescale simonPhysicalFieldJet_spineRescale smul_zero_clm
  from Schauder.Analyticity.ProjectedSystem.StationarySystem.SimonLowPhysicalBalanceDilation

set_option maxHeartbeats 1500000 in
private theorem simonHighAmplitudeChartCoefficient_spineRescale
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1) (hk₂ : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (η : C(Γ, Vec d))
    (c : Fin ((n + 1) + 1)) (i : Fin A.count) (p : Point n) (x : Vec l) :
    simonPhysicalAmplitudeChartCoefficient A v hk a b H 0 0 η c i (spineRescale y₀ ρ p) x =
      (ρ ^ (k - 2) * Fin.cases 1 (fun _ => ρ) c) *
        simonPhysicalAmplitudeChartCoefficient A v hk
          (fun q => ρ⁻¹ • a (spineRescale y₀ ρ q)) (b ∘ spineRescale y₀ ρ)
          (fun q => ρ⁻¹ • H (spineRescale y₀ ρ q)) 0 0 η c i p x := by
  let q := spineRescale y₀ ρ p
  have hr : q.1 = ρ * p.1 := rfl
  have hri : q.1⁻¹ = ρ⁻¹ * p.1⁻¹ := by rw [hr, mul_inv_rev, mul_comm]
  have hzeroLabel (r : ℝ) : r • (0 : Point n →L[ℝ] linkDegreeOneSubspace A k) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [smul_apply, zero_apply, smul_zero]
  have hvalue : simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η q i x =
      ρ⁻¹ • simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η p i x := by
    simp only [simonAmplitudeValueJet, Prod.smul_mk, smul_zero, smul_smul, hri]
    rw [smul_zero_clm (X := Point n) ρ⁻¹]
  have hgrad (L : Point n →L[ℝ] ℝ) :
      simonAmplitudeGradientJet A 0 (0 : linkDegreeOneSubspace A k) η q i x L =
        simonAmplitudeGradientJet A 0 (0 : linkDegreeOneSubspace A k) η p i x L := by
    simp only [simonAmplitudeGradientJet, ContinuousLinearMap.smulRight_zero, hzeroLabel]
  have hexp : k - 1 = k - 2 + 1 := by omega
  have hpow : ρ ^ (k - 1) = ρ ^ (k - 2) * ρ := by rw [hexp, pow_succ]
  unfold simonPhysicalAmplitudeChartCoefficient
  rw [simonPhysicalFieldJet_spineRescale a b H y₀ hρ]
  let J := fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x)
    (simonPhysicalFieldJet A a b H q i x)
  let V := Real.sqrt (linkChartMetric (A.param i) x).det
  change (q.1 ^ (k - 1) * V) * J (Fin.cases (simonAmplitudeValueJet A 0 η q i x)
    (fun j => simonAmplitudeGradientJet A 0 0 η q i x (simonBaseCoordinate n j)) c) =
    (ρ ^ (k - 2) * Fin.cases 1 (fun _ => ρ) c) *
      ((p.1 ^ (k - 1) * V) * J (Fin.cases (simonAmplitudeValueJet A 0 η p i x)
        (fun j => simonAmplitudeGradientJet A 0 0 η p i x (simonBaseCoordinate n j)) c))
  refine Fin.cases ?_ (fun _ => ?_) c
  · simp only [Fin.cases_zero, hvalue, hr, mul_pow, mul_one, map_smul, smul_eq_mul, hpow]
    field_simp [hρ]
  · simp only [Fin.cases_succ, hgrad, hr, mul_pow, hpow]
    ring

private theorem simonHighAmplitudeCoefficient_spineRescale
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (hk₂ : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (η : C(Γ, Vec d))
    (c : Fin ((n + 1) + 1)) (p : Point n) :
    simonPhysicalAmplitudeCoefficient A D v hk a b H 0 0 η c (spineRescale y₀ ρ p) =
      (ρ ^ (k - 2) * Fin.cases 1 (fun _ => ρ) c) *
        simonPhysicalAmplitudeCoefficient A D v hk
          (fun q => ρ⁻¹ • a (spineRescale y₀ ρ q)) (b ∘ spineRescale y₀ ρ)
          (fun q => ρ⁻¹ • H (spineRescale y₀ ρ q)) 0 0 η c p := by
  unfold simonPhysicalAmplitudeCoefficient
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  exact congrArg (fun f => ∫ x in simonPrecompactAngularCell D j, f x)
    (funext fun x => simonHighAmplitudeChartCoefficient_spineRescale v hk hk₂ a b H y₀ hρ
      η c (D.index j) p x)

/-- In the high-mode Euler balance, dilating the background fields by the
canonical spinal rescaling preserves the angular test and contributes a
factor of `ρ^(k-2)` to the unnormalized balance. -/
theorem simonPhysicalTestedBalance_spineRescale_high
    (A : LinkAtlas l Γ) (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1) (hk₂ : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (η : C(Γ, Vec d)) (p : Point n) :
    ρ ^ (k - 2) * simonPhysicalTestedBalance A D v hk
      (fun q => ρ⁻¹ • a (spineRescale y₀ ρ q)) (b ∘ spineRescale y₀ ρ)
      (fun q => ρ⁻¹ • H (spineRescale y₀ ρ q)) 0 0 η p =
      simonPhysicalTestedBalance A D v hk a b H 0 0 η (spineRescale y₀ ρ p) := by
  let T := spineRescale y₀ ρ
  let C := simonPhysicalAmplitudeCoefficient A D v hk a b H 0 0 η
  let U := simonPhysicalAmplitudeCoefficient A D v hk (fun q => ρ⁻¹ • a (T q))
    (b ∘ T) (fun q => ρ⁻¹ • H (T q)) 0 0 η
  have hC (c : Fin ((n + 1) + 1)) (q : Point n) :
      C c (T q) = (ρ ^ (k - 2) * Fin.cases 1 (fun _ => ρ) c) * U c q :=
    simonHighAmplitudeCoefficient_spineRescale D v hk hk₂ a b H y₀ hρ η c q
  have hderiv (j : Fin (n + 1)) : ρ ^ (k - 2) * dirDeriv (coordDir n j) (U j.succ) p =
      dirDeriv (coordDir n j) (C j.succ) (T p) := by
    have he : C j.succ ∘ T = (ρ ^ (k - 2) * ρ) • U j.succ := by
      funext q
      exact hC j.succ q
    have hh := congrArg (fun f : Point n → ℝ => fderiv ℝ f p (coordDir n j)) he
    rw [fderiv_spineRescale, fderiv_const_smul_field, Pi.smul_apply] at hh
    simp only [smul_apply, smul_eq_mul] at hh
    change ρ * dirDeriv (coordDir n j) (C j.succ) (T p) =
      (ρ ^ (k - 2) * ρ) * dirDeriv (coordDir n j) (U j.succ) p at hh
    apply mul_left_cancel₀ hρ
    calc
      _ = (ρ ^ (k - 2) * ρ) * dirDeriv (coordDir n j) (U j.succ) p := by ring
      _ = _ := hh.symm
  change ρ ^ (k - 2) * ((∑ j, dirDeriv (coordDir n j) (U j.succ) p) - U 0 p) =
    (∑ j, dirDeriv (coordDir n j) (C j.succ) (T p)) - C 0 (T p)
  rw [mul_sub, Finset.mul_sum, hC 0]
  simp only [hderiv, Fin.cases_zero, mul_one]

end
end Schauder.Analyticity
