import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiPointwise
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalization

/-! # Spinal dilation of the physical low-mode Euler balances -/

namespace Schauder.Analyticity

open MeasureTheory

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem fderiv_spineRescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point n → E) (y₀ : Vec n) (ρ : ℝ) (p : Point n) :
    fderiv ℝ (f ∘ spineRescale y₀ ρ) p = ρ • fderiv ℝ f (spineRescale y₀ ρ p) := by
  let c : Point n := (0, y₀)
  have h (q : Point n) : c + ρ • q = spineRescale y₀ ρ q := by
    apply Prod.ext
    · change 0 + ρ * q.1 = ρ * q.1
      exact zero_add _
    · rfl
  have h' : (f ∘ spineRescale y₀ ρ) = fun q => (fun x => f (c + x)) (ρ • q) :=
    funext fun q => congrArg f (h q).symm
  have hd := fderiv_comp_smul (f := fun x : Point n => f (c + x)) (x := p) ρ
  rw [fderiv_comp_add_left, h] at hd
  exact (congrArg (fun g => fderiv ℝ g p) h').trans hd

private theorem fderiv_smul_spineRescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point n → E) (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (p : Point n) :
    fderiv ℝ (fun q => ρ⁻¹ • f (spineRescale y₀ ρ q)) p = fderiv ℝ f (spineRescale y₀ ρ p) := by
  change fderiv ℝ (ρ⁻¹ • (f ∘ spineRescale y₀ ρ)) p = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_spineRescale, smul_smul,
    inv_mul_cancel₀ hρ, one_smul]

private theorem simonPhysicalFieldJet_spineRescale
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (p : Point n) (i : Fin A.count) (x : Vec l) :
    simonPhysicalFieldJet A (fun q => ρ⁻¹ • a (spineRescale y₀ ρ q)) (b ∘ spineRescale y₀ ρ)
      (fun q => ρ⁻¹ • H (spineRescale y₀ ρ q)) p i x =
      simonPhysicalFieldJet A a b H (spineRescale y₀ ρ p) i x := by
  let T := spineRescale y₀ ρ
  let q := T p
  let baseHeight (y : Point n) := H y (A.param i x)
  let angularHeight (y : Vec l) := H q (A.param i y)
  have hr : p.1 * ρ = q.1 := mul_comm _ _
  have hi : p.1⁻¹ * ρ⁻¹ = q.1⁻¹ := by change _ = (ρ * p.1)⁻¹; rw [mul_inv_rev]
  have ha := fderiv_smul_spineRescale a y₀ hρ p
  have hb : p.1 • fderiv ℝ (b ∘ T) p = q.1 • fderiv ℝ b q := by
    calc
      _ = p.1 • (ρ • fderiv ℝ b q) := congrArg (p.1 • ·) (fderiv_spineRescale b y₀ ρ p)
      _ = _ := by rw [smul_smul, hr]
  have hValue : p.1⁻¹ • (ρ⁻¹ • baseHeight q) = q.1⁻¹ • baseHeight q := by
    rw [smul_smul, hi]
  have hBase := fderiv_smul_spineRescale baseHeight y₀ hρ p
  have hAngular : p.1⁻¹ • fderiv ℝ (ρ⁻¹ • angularHeight) x =
      q.1⁻¹ • fderiv ℝ angularHeight x := by
    rw [fderiv_const_smul_field, Pi.smul_apply, smul_smul, hi]
  exact congrArg₂ Prod.mk rfl (congrArg₂ Prod.mk ha (congrArg₂ Prod.mk hb
    (congrArg₂ Prod.mk hValue (congrArg₂ Prod.mk hBase hAngular))))

private theorem smul_zero_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (t : ℝ) :
    t • (0 : X →L[ℝ] Vec d) = 0 := by
  apply ContinuousLinearMap.ext
  intro y
  simp only [smul_apply, zero_apply, smul_zero]

set_option maxHeartbeats 1500000 in
private theorem simonLowAmplitudeChartCoefficient_spineRescale
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (w : Vec d) (β : linkDegreeOneSubspace A k)
    (c : Fin ((n + 1) + 1)) (i : Fin A.count) (p : Point n) (x : Vec l) :
    simonPhysicalAmplitudeChartCoefficient A v hk a b H (ρ • w) β 0 c i (spineRescale y₀ ρ p) x =
      (ρ ^ (k - 1) * Fin.cases 1 (fun _ => ρ) c) *
        simonPhysicalAmplitudeChartCoefficient A v hk
          (fun q => ρ⁻¹ • a (spineRescale y₀ ρ q)) (b ∘ spineRescale y₀ ρ)
          (fun q => ρ⁻¹ • H (spineRescale y₀ ρ q)) w β 0 c i p x := by
  let q := spineRescale y₀ ρ p
  have hr : q.1 = ρ * p.1 := rfl
  have hvalue : simonAmplitudeValueJet A β (0 : C(Γ, Vec d)) q i x =
      simonAmplitudeValueJet A β (0 : C(Γ, Vec d)) p i x := by
    have hzero : fderiv ℝ (fun _ : Vec l => (0 : Vec d)) x = 0 := fderiv_const_apply _
    simp only [simonAmplitudeValueJet, ContinuousMap.zero_apply, hzero, smul_zero]
    rw [smul_zero_clm (X := Vec l) q.1⁻¹, smul_zero_clm (X := Vec l) p.1⁻¹]
  have hgrad (L : Point n →L[ℝ] ℝ) :
      simonAmplitudeGradientJet A (ρ • w) β (0 : C(Γ, Vec d)) q i x L =
        ρ • simonAmplitudeGradientJet A w β (0 : C(Γ, Vec d)) p i x L := by
    have hw : L.smulRight (ρ • w) = ρ • L.smulRight w := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_comm (L y) ρ]
    simp only [simonAmplitudeGradientJet, ContinuousMap.zero_apply, ContinuousLinearMap.smulRight_zero,
      hw, Prod.smul_mk, smul_zero, smul_smul, ← hr]
    rw [smul_zero_clm (X := Point n) ρ, smul_zero_clm (X := Vec l) ρ]
  unfold simonPhysicalAmplitudeChartCoefficient
  rw [simonPhysicalFieldJet_spineRescale a b H y₀ hρ]
  let J := fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x) (simonPhysicalFieldJet A a b H q i x)
  let V := Real.sqrt (linkChartMetric (A.param i) x).det
  change (q.1 ^ (k - 1) * V) * J (Fin.cases (simonAmplitudeValueJet A β 0 q i x)
    (fun j => simonAmplitudeGradientJet A (ρ • w) β 0 q i x (simonBaseCoordinate n j)) c) =
    (ρ ^ (k - 1) * Fin.cases 1 (fun _ => ρ) c) *
      ((p.1 ^ (k - 1) * V) * J (Fin.cases (simonAmplitudeValueJet A β 0 p i x)
        (fun j => simonAmplitudeGradientJet A w β 0 p i x (simonBaseCoordinate n j)) c))
  refine Fin.cases ?_ (fun _ => ?_) c
  · simp only [Fin.cases_zero, hvalue, hr, mul_pow, mul_one]
    ring
  · simp only [Fin.cases_succ, hgrad, map_smul, smul_eq_mul, hr, mul_pow]
    ring

private theorem simonLowAmplitudeCoefficient_spineRescale
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (w : Vec d) (β : linkDegreeOneSubspace A k)
    (c : Fin ((n + 1) + 1)) (p : Point n) :
    simonPhysicalAmplitudeCoefficient A D v hk a b H (ρ • w) β 0 c (spineRescale y₀ ρ p) =
      (ρ ^ (k - 1) * Fin.cases 1 (fun _ => ρ) c) *
        simonPhysicalAmplitudeCoefficient A D v hk
          (fun q => ρ⁻¹ • a (spineRescale y₀ ρ q)) (b ∘ spineRescale y₀ ρ)
          (fun q => ρ⁻¹ • H (spineRescale y₀ ρ q)) w β 0 c p := by
  unfold simonPhysicalAmplitudeCoefficient
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_const_mul]
  exact congrArg (fun f => ∫ x in simonPrecompactAngularCell D j, f x)
    (funext fun x => simonLowAmplitudeChartCoefficient_spineRescale v hk a b H y₀ hρ w β c (D.index j) p x)

/-- Under spinal dilation the raw low Euler balance scales by `ρ^(k-1)`
when the physical translation test is multiplied by `ρ` and the degree-one
test is unchanged. The label-gradient column has one more radial factor than
the translation-gradient column. -/
theorem simonPhysicalTestedBalance_spineRescale_low
    (A : LinkAtlas l Γ) (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) (w : Vec d) (β : linkDegreeOneSubspace A k) (p : Point n) :
    ρ ^ (k - 1) * simonPhysicalTestedBalance A D v hk
      (fun q => ρ⁻¹ • a (spineRescale y₀ ρ q)) (b ∘ spineRescale y₀ ρ)
      (fun q => ρ⁻¹ • H (spineRescale y₀ ρ q)) w β 0 p =
      simonPhysicalTestedBalance A D v hk a b H (ρ • w) β 0 (spineRescale y₀ ρ p) := by
  let T := spineRescale y₀ ρ
  let C := simonPhysicalAmplitudeCoefficient A D v hk a b H (ρ • w) β 0
  let U := simonPhysicalAmplitudeCoefficient A D v hk (fun q => ρ⁻¹ • a (T q))
    (b ∘ T) (fun q => ρ⁻¹ • H (T q)) w β 0
  have hC (c : Fin ((n + 1) + 1)) (q : Point n) :
      C c (T q) = (ρ ^ (k - 1) * Fin.cases 1 (fun _ => ρ) c) * U c q :=
    simonLowAmplitudeCoefficient_spineRescale D v hk a b H y₀ hρ w β c q
  have hderiv (j : Fin (n + 1)) : ρ ^ (k - 1) * dirDeriv (coordDir n j) (U j.succ) p =
      dirDeriv (coordDir n j) (C j.succ) (T p) := by
    have he : C j.succ ∘ T = (ρ ^ (k - 1) * ρ) • U j.succ := by
      funext q
      exact hC j.succ q
    have hh := congrArg (fun f : Point n → ℝ => fderiv ℝ f p (coordDir n j)) he
    rw [fderiv_spineRescale, fderiv_const_smul_field, Pi.smul_apply] at hh
    simp only [smul_apply, smul_eq_mul] at hh
    change ρ * dirDeriv (coordDir n j) (C j.succ) (T p) =
      (ρ ^ (k - 1) * ρ) * dirDeriv (coordDir n j) (U j.succ) p at hh
    apply mul_left_cancel₀ hρ
    calc
      _ = (ρ ^ (k - 1) * ρ) * dirDeriv (coordDir n j) (U j.succ) p := by ring
      _ = _ := hh.symm
  change ρ ^ (k - 1) * ((∑ j, dirDeriv (coordDir n j) (U j.succ) p) - U 0 p) =
    (∑ j, dirDeriv (coordDir n j) (C j.succ) (T p)) - C 0 (T p)
  rw [mul_sub, Finset.mul_sum, hC 0]
  simp only [hderiv, Fin.cases_zero, mul_one]

end
end Schauder.Analyticity
