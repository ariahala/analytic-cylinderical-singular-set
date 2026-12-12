import Schauder.Estimates.Translation.Trace.TraceCoordinateProfiles
import Schauder.Estimates.Translation.Trace.TraceProfileHolder
import Schauder.Estimates.Translation.Trace.TraceMollifyProfileZero
import Schauder.Estimates.Translation.Forcing.ForcingTraceRegularization

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open MeasureTheory Set Filter
open scoped BigOperators NNReal Topology Convolution

private theorem scale_pow_smul_traceProfileConvolution_eq
    {n : ℕ} (j : ℕ) (ψ : Vec n → ℝ) (F : Vec n → E)
    {p : Point n} (hp : 0 < p.1) :
    p.1 ^ j • traceProfileConvolution j ψ F p = traceProfileIntegral ψ F p := by
  have h := scale_pow_smul_traceProfile_convolution_eq j ψ F hp p.2
  rw [← MeasureTheory.convolution_flip] at h
  exact h

/-- The weighted first and second coordinate derivatives of the smoothed
forcing trace have joint Hölder bounds and radial decay. The profile
constants depend only on the tangential dimension. -/
theorem exists_traceMollify_weighted_coordinate_bounds (n : ℕ) :
    ∃ A : Fin (n + 1) → ℝ≥0, ∃ B : Fin (n + 1) → Fin (n + 1) → ℝ≥0,
    ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      {H α : ℝ≥0} (hα : 0 < α) {F : Vec n → E},
    HolderWith H α F →
    let S := traceMollify (standardTraceBump n) F
    let J₁ (i : Fin (n + 1)) (p : Point n) := p.1 • dirDeriv (coordDir n i) S p
    let J₂ (i j : Fin (n + 1)) (p : Point n) :=
      p.1 ^ 2 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) S) p
    (∀ i p, p ∈ cylinder n 1 → ‖J₁ i p‖ ≤ (A i : ℝ) * ((H : ℝ) * p.1 ^ (α : ℝ))) ∧
    (∀ i p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖J₁ i p - J₁ i q‖ ≤ (A i : ℝ) * ((H : ℝ) * jointDist p q ^ (α : ℝ))) ∧
    (∀ i j p, p ∈ cylinder n 1 → ‖J₂ i j p‖ ≤ (B i j : ℝ) * ((H : ℝ) * p.1 ^ (α : ℝ))) ∧
    (∀ i j p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖J₂ i j p - J₂ i j q‖ ≤ (B i j : ℝ) * ((H : ℝ) * jointDist p q ^ (α : ℝ))) := by
  let φ := standardTraceBump n
  let ψ := φ.normed (volume : Measure (Vec n))
  let P (i : Fin (n + 1)) := traceCoordinateKernel 0 i ψ
  let Q (i j : Fin (n + 1)) := traceCoordinateKernel 1 i (P j)
  let M (κ : Vec n → ℝ) : ℝ≥0 :=
    ⟨∫ z, ‖κ z‖, integral_nonneg (fun _ => norm_nonneg _)⟩
  refine ⟨fun i => M (P i), fun i j => M (Q i j), ?_⟩
  intro E _ _ _ H α hα F hF S J₁ J₂
  let U : Set (Point n) := Ioo (0 : ℝ) 1 ×ˢ univ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_univ
  have hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ := φ.contDiff_normed
  have hK : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) 1 := by
    rw [show tsupport ψ = Metric.closedBall 0 φ.rOut from φ.tsupport_normed_eq]
    exact Metric.closedBall_subset_closedBall le_rfl
  have hP (i : Fin (n + 1)) := traceCoordinateKernel_properties 0 i hψ hK
  have hPzero (i : Fin (n + 1)) : (∫ z, P i z) = 0 := (hP i).2.2 (Or.inl rfl)
  have hQ (i j : Fin (n + 1)) :=
    traceCoordinateKernel_properties 1 i (hP j).1 (hP j).2.1
  have hS (p : Point n) (hp : p ∈ U) : S p = traceProfileConvolution 0 ψ F p := by
    obtain ⟨r, y⟩ := p
    exact traceMollify_eq_scaledTraceProfile_zero_integral φ F hp.1.1 y
  have hfirst (i : Fin (n + 1)) (p : Point n) (hp : p ∈ U) :
      dirDeriv (coordDir n i) S p = traceProfileConvolution 1 (P i) F p := by
    have he : S =ᶠ[𝓝 p] traceProfileConvolution 0 ψ F := by
      filter_upwards [hU.mem_nhds hp] with q hq using hS q hq
    unfold dirDeriv
    rw [he.fderiv_eq]
    exact dirDeriv_traceProfileConvolution_coord 0 i hψ hK hα hF hp.1.1 hp.1.2
  have hsecond (i j : Fin (n + 1)) (p : Point n) (hp : p ∈ U) :
      dirDeriv (coordDir n i) (dirDeriv (coordDir n j) S) p =
        traceProfileConvolution 2 (Q i j) F p := by
    have he : dirDeriv (coordDir n j) S =ᶠ[𝓝 p] traceProfileConvolution 1 (P j) F := by
      filter_upwards [hU.mem_nhds hp] with q hq using hfirst j q hq
    unfold dirDeriv at ⊢
    have hf := he.fderiv_eq (𝕜 := ℝ)
    change fderiv ℝ (dirDeriv (coordDir n j) S) p (coordDir n i) = _
    rw [hf]
    exact dirDeriv_traceProfileConvolution_coord 1 i (hP j).1 (hP j).2.1 hα hF hp.1.1 hp.1.2
  have hJ₁ (i : Fin (n + 1)) (p : Point n) (hp : p ∈ cylinder n 1) :
      J₁ i p = traceProfileIntegral (P i) F p := by
    change p.1 • dirDeriv (coordDir n i) S p = _
    rw [hfirst i p ⟨hp.1, mem_univ _⟩, ← pow_one p.1]
    exact scale_pow_smul_traceProfileConvolution_eq 1 (P i) F hp.1.1
  have hJ₂ (i j : Fin (n + 1)) (p : Point n) (hp : p ∈ cylinder n 1) :
      J₂ i j p = traceProfileIntegral (Q i j) F p := by
    change p.1 ^ 2 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) S) p = _
    rw [hsecond i j p ⟨hp.1, mem_univ _⟩]
    exact scale_pow_smul_traceProfileConvolution_eq 2 (Q i j) F hp.1.1
  have hsize {κ : Vec n → ℝ} (hs : Continuous κ)
      (hKκ : tsupport κ ⊆ Metric.closedBall (0 : Vec n) 1) (hzero : (∫ z, κ z) = 0)
      (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖traceProfileIntegral κ F p‖ ≤ (M κ : ℝ) * ((H : ℝ) * p.1 ^ (α : ℝ)) := by
    have h := norm_sub_traceProfileIntegral_le_holder hs hKκ hα hF p (0, p.2)
    rw [traceProfileIntegral_zero_of_integral_eq_zero hzero, sub_zero] at h
    change ‖traceProfileIntegral κ F p‖ ≤ (∫ z : Vec n, ‖κ z‖) * ((H : ℝ) * p.1 ^ (α : ℝ))
    simpa only [jointDist, sub_zero, sub_self, norm_zero, add_zero, abs_of_pos hp.1.1] using h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i p hp
    rw [hJ₁ i p hp]
    exact hsize (hP i).1.continuous (hP i).2.1 (hPzero i) p hp
  · intro i p q hp hq
    rw [hJ₁ i p hp, hJ₁ i q hq]
    exact norm_sub_traceProfileIntegral_le_holder (hP i).1.continuous (hP i).2.1 hα hF p q
  · intro i j p hp
    rw [hJ₂ i j p hp]
    exact hsize (hQ i j).1.continuous (hQ i j).2.1 ((hQ i j).2.2 (Or.inr (hPzero j))) p hp
  · intro i j p q hp hq
    rw [hJ₂ i j p hp, hJ₂ i j q hq]
    exact norm_sub_traceProfileIntegral_le_holder (hQ i j).1.continuous (hQ i j).2.1 hα hF p q

end Schauder
