import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonChartSobolevCovectorRealization
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonFiniteCoverWeightedRemainder

/-! # Mixed Sobolev bounds for the full angular area covector -/

namespace Schauder.Analyticity

open BesselPotentialSpace Metric Module Set Filter
open scoped BesselPotentialSpace ENNReal NNReal Topology

noncomputable section

section Chart

variable {E P ι κ : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] {s : ℝ}

/-- The first-order part of the chart area covector, summed over the jet coordinates.
The coefficient of each coordinate is the corresponding derivative at the zero jet. -/
def chartSobolevCovectorLinearization (hs : finrank ℝ E < 2 * s) (e : ι → P)
    (J : P → P →L[ℝ] H^{s}(E)) (w : κ → P) :
    (ι → H^{s}(E)) →L[ℝ] (κ → H^{s}(E)) :=
  ContinuousLinearMap.pi fun b => ∑ a,
    (((mulCLM hs) (fderiv ℝ J 0 (e a) (w b))).restrictScalars ℝ).comp
      (ContinuousLinearMap.proj (R := ℝ) a)

/-- Evaluation on a real coordinate field recovers the derivative of the
pointwise covector at the zero jet. -/
theorem chartSobolevCovectorLinearization_pointwise
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (e : ι → P)
    {r : ℝ} (hr : 0 < r) {J : P → P →L[ℝ] H^{s}(E)}
    (hJ : AnalyticOnNhd ℝ J (ball 0 r)) (x : E) (Jx : P → P →L[ℝ] ℝ)
    (hEval : ∀ j ∈ ball (0 : P) r, ∀ z : P,
      (chartBesselPointEvalL hs h₀ x (J j z)).re = Jx j z)
    (w : κ → P) (u : ι → H^{s}(E))
    (hReal : ∀ a, (((chartBesselPointEvalL hs h₀ x (u a)).re : ℝ) : ℂ) =
      chartBesselPointEvalL hs h₀ x (u a)) (b : κ) :
    (chartBesselPointEvalL hs h₀ x (chartSobolevCovectorLinearization hs e J w u b)).re =
      fderiv ℝ Jx 0 (chartBesselRealJet hs h₀ e u x) (w b) := by
  let ev := (chartBesselPointEvalL hs h₀ x).restrictScalars ℝ
  let L := (ContinuousLinearMap.compL ℝ P (H^{s}(E)) ℝ) (Complex.reCLM.comp ev)
  have hNear : Jx =ᶠ[𝓝 0] L ∘ J := by
    filter_upwards [ball_mem_nhds (0 : P) hr] with j hj
    ext z
    exact (hEval j hj z).symm
  have hL := L.hasFDerivAt.comp 0 (hJ 0 (mem_ball_self hr)).differentiableAt.hasFDerivAt
  have hDerivative : fderiv ℝ Jx 0 = L.comp (fderiv ℝ J 0) :=
    (hL.congr_of_eventuallyEq hNear).fderiv
  simp only [chartSobolevCovectorLinearization, ContinuousLinearMap.pi_apply,
    sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    map_sum, map_smul, Complex.re_sum, hDerivative,
    chartBesselRealJet, L, ev, ContinuousLinearMap.compL_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (chartBesselPointEvalL hs h₀ x
      (mulCLM hs (fderiv ℝ J 0 (e a) (w b)) (u a))).re =
      (chartBesselPointEvalL hs h₀ x (u a)).re *
        (chartBesselPointEvalL hs h₀ x (fderiv ℝ J 0 (e a) (w b))).re
  rw [chartBesselPointEvalL_mulCLM, Complex.mul_re, ← hReal a]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_comm _ _

end Chart

section Cover

variable {P ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι] [Fintype κ]
  {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 600000 in
/-- Realize the nonlinear angular remainder simultaneously in every fixed direction and
each chart. The same evaluation formulas identify the constant and linear model terms. -/
theorem exists_simonAngularFluxSobolevRealization
    (D : AnnularChartCover A) (v : P → NormalSection Γ) (hk : k = l + 1) (m : ℕ)
    (hs : finrank ℝ (Vec l) < 2 * (m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l)
    (w : Fin D.count → κ → SimonAreaFirstJet P n d l) (Ω : Fin D.count → Set (Vec l))
    {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ j ∈ ball (0 : SimonAreaFirstJet P n d l) r,
      ∀ x ∈ Ω i, ∀ z : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hs (Nat.cast_nonneg m) x (fderiv ℝ (F i) j z)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) j z) :
    ∃ (δ : ℝ) (G : Fin D.count → (ι → H^{(m : ℝ)}(Vec l)) → κ → H^{(m : ℝ)}(Vec l)),
      0 < δ ∧ ∀ i, AnalyticOnNhd ℝ (G i) (ball 0 δ) ∧ G i 0 = 0 ∧ fderiv ℝ (G i) 0 = 0 ∧
        ∀ u ∈ ball (0 : ι → H^{(m : ℝ)}(Vec l)) δ, ∀ x ∈ Ω i,
          (∀ a, (((chartBesselPointEvalL hs (Nat.cast_nonneg m) x (u a)).re : ℝ) : ℂ) =
            chartBesselPointEvalL hs (Nat.cast_nonneg m) x (u a)) →
          let j := chartBesselRealJet hs (Nat.cast_nonneg m) e u x
          let Jx := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)
          j ∈ ball (0 : SimonAreaFirstJet P n d l) r ∧ ∀ b,
            (chartBesselPointEvalL hs (Nat.cast_nonneg m) x
              (fderiv ℝ (F i) 0 (w i b))).re = Jx 0 (w i b) ∧
            (chartBesselPointEvalL hs (Nat.cast_nonneg m) x
              (chartSobolevCovectorLinearization hs e (fderiv ℝ (F i)) (w i) u b)).re =
                fderiv ℝ Jx 0 j (w i b) ∧
            (chartBesselPointEvalL hs (Nat.cast_nonneg m) x (G i u b)).re =
              (Jx j - Jx 0 - fderiv ℝ Jx 0 j) (w i b) := by
  let J := SimonAreaFirstJet P n d l
  let X := ι → H^{(m : ℝ)}(Vec l)
  let Jx (i : Fin D.count) (x : Vec l) : J → J →L[ℝ] ℝ :=
    fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)
  have hLocal (i : Fin D.count) (b : κ) :=
    exists_chartSobolevCovectorRemainder_realization hs (Nat.cast_nonneg m) e hr
      (hF i) (Jx i) (hEval i) (w i b)
  choose δ G hδ hG h₀ h₁ hRep using hLocal
  obtain ⟨K,hK,hJet⟩ := exists_norm_chartBesselJet_le hs (Nat.cast_nonneg m) e
  have hCommon : ∀ᶠ u : X in 𝓝 0, ∀ i b, u ∈ ball 0 (δ i b) :=
    eventually_all.2 fun i => eventually_all.2 fun b => ball_mem_nhds 0 (hδ i b)
  obtain ⟨ρ,hρ,hSub⟩ := Metric.mem_nhds_iff.mp hCommon
  let ε := min ρ (r / (1 + K))
  have hDen : 0 < 1 + K := by positivity
  have hSub' : ball (0 : X) ε ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  refine ⟨ε,fun i u b => G i b u,lt_min hρ (div_pos hr hDen),?_⟩
  intro i
  have hAnalytic : AnalyticOnNhd ℝ (fun u b => G i b u) (ball (0 : X) ε) :=
    fun u hu => AnalyticAt.pi fun b => hG i b u (hSub (hSub' hu) i b)
  refine ⟨hAnalytic,funext (h₀ i),?_,?_⟩
  · have h := hasFDerivAt_pi.mpr (fun b : κ =>
      (hG i b 0 (mem_ball_self (hδ i b))).differentiableAt.hasFDerivAt)
    rw [h.fderiv]
    apply ContinuousLinearMap.ext
    intro u
    funext b
    simp only [ContinuousLinearMap.pi_apply, h₁ i b, zero_apply, Pi.zero_apply]
  · intro u hu x hx hReal j
    have hSize : ‖u‖ < r / (1 + K) :=
      (mem_ball_zero_iff.mp hu).trans_le (min_le_right _ _)
    have hj : j ∈ ball (0 : J) r := by
      apply mem_ball_zero_iff.mpr
      calc
        ‖j‖ ≤ K * ‖u‖ := hJet u x
        _ ≤ ‖u‖ * (1 + K) := by
          rw [mul_comm K ‖u‖]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
        _ < r := (lt_div_iff₀ hDen).mp hSize
    exact ⟨hj,fun b => ⟨hEval i 0 (mem_ball_self hr) x hx (w i b),
      chartSobolevCovectorLinearization_pointwise hs (Nat.cast_nonneg m) e hr (hF i) x (Jx i x)
        (fun a ha => hEval i a ha x hx) (w i) u hReal b,
      (hRep i b u (hSub (hSub' hu) i b) x hx hReal).2⟩⟩

end Cover

section Estimates

variable {I : Type*} [Fintype I] {J H : I → Type*}
  [∀ i, NormedAddCommGroup (J i)] [∀ i, NormedSpace ℝ (J i)]
  [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℝ (H i)]

/-- The entire flux on the finite chart cover, including its constant and linear model terms. -/
def finiteCoverAngularFlux (K : ∀ i, H i) (L : ∀ i, J i →L[ℝ] H i)
    (G : ∀ i, J i → H i) (u : ∀ i, J i) : ∀ i, H i :=
  fun i => K i + L i (u i) + G i (u i)

set_option maxHeartbeats 600000 in
/-- Uniform mixed bounds for the full angular flux and its model and remainder terms.
The estimates use the joint Hölder norm in the base variables with values in the finite
array of angular Sobolev spaces. The same constant controls comparison of two jets. -/
theorem exists_finiteCoverAngularFlux_cylHolder_bounds
    (K : ∀ i, H i) (L : ∀ i, J i →L[ℝ] H i) (G : ∀ i, J i → H i)
    (hG : ∀ i, ContDiffAt ℝ 2 (G i) 0) (h₀ : ∀ i, G i 0 = 0)
    (h₁ : ∀ i, fderiv ℝ (G i) 0 = 0) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {n : ℕ} (α : ℝ≥0) (R B : ℝ), 0 ≤ B → B < ρ →
      cylHolder (n := n) α R (fun _ => K) ≤ ENNReal.ofReal C ∧
      (∀ u : Point n → (∀ i, J i), cylHolder α R u ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => finiteCoverChartMap (fun i => L i) (u p)) ≤ ENNReal.ofReal (C * B) ∧
        cylHolder α R (fun p => finiteCoverChartMap G (u p)) ≤ ENNReal.ofReal (C * B ^ 2) ∧
        cylHolder α R (fun p => finiteCoverAngularFlux K L G (u p)) ≤ ENNReal.ofReal (C * (1 + B))) ∧
      ∀ (u v : Point n → (∀ i, J i)) (D : ℝ), 0 ≤ D →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R v ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => u p - v p) ≤ ENNReal.ofReal D →
        cylHolder α R (fun p => finiteCoverChartMap G (u p) - finiteCoverChartMap G (v p)) ≤
          ENNReal.ofReal (C * B * D) ∧
        cylHolder α R (fun p => finiteCoverAngularFlux K L G (u p) -
          finiteCoverAngularFlux K L G (v p)) ≤ ENNReal.ofReal (C * D) := by
  obtain ⟨Q,hQ,r,hr,hRem⟩ := exists_finiteCoverChartMap_cylHolder_quadratic G hG h₀ h₁
  let A : (∀ i, J i) →L[ℝ] (∀ i, H i) :=
    ContinuousLinearMap.pi fun i => (L i).comp (ContinuousLinearMap.proj (R := ℝ) i)
  let C : ℝ := ‖K‖ + ‖A‖ + Q
  have hKC : ‖K‖ ≤ C := by dsimp [C]; linarith only [norm_nonneg A, hQ]
  have hAC : ‖A‖ ≤ C := by dsimp [C]; linarith only [norm_nonneg K, hQ]
  have hQC : Q ≤ C := by dsimp [C]; linarith only [norm_nonneg K, norm_nonneg A]
  refine ⟨C,(norm_nonneg K).trans hKC,min 1 r,lt_min zero_lt_one hr,?_⟩
  intro n α R B hB hSmall
  obtain ⟨hSize,hDiff⟩ := hRem (n := n) α R B hB (hSmall.trans_le (min_le_right 1 r))
  have hB₁ : B ≤ 1 := hSmall.le.trans (min_le_left 1 r)
  have hB₂ : B ^ 2 ≤ B := by
    calc
      B ^ 2 = B * B := pow_two B
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hB₁ hB
      _ = B := mul_one B
  have hK : cylHolder (n := n) α R (fun _ => K) ≤ ENNReal.ofReal ‖K‖ := by
    change cylHolder (n := n) α R (fun _ => K) ≤ ENNReal.ofReal (‖K‖₊ : ℝ)
    rw [ENNReal.ofReal_coe_nnreal, ← add_zero ‖K‖₊]
    exact cylHolder_le_of_pointwise (n := n) α R (fun _ => K) ‖K‖₊ 0 (fun _ _ => le_rfl)
      (fun _ _ _ _ => by simp only [sub_self, norm_zero, NNReal.coe_zero, zero_mul, le_refl])
  have hLinear (u : Point n → (∀ i, J i)) (S : ℝ)
      (hu : cylHolder α R u ≤ ENNReal.ofReal S) :
      cylHolder α R (A ∘ u) ≤ ENNReal.ofReal (‖A‖ * S) := by
    calc
      _ ≤ (‖A‖₊ : ℝ≥0∞) * cylHolder α R u := cylHolder_comp_clm_le A le_rfl α R _
      _ ≤ (‖A‖₊ : ℝ≥0∞) * ENNReal.ofReal S := mul_le_mul_right hu _
      _ = _ := by
        change (‖A‖₊ : ℝ≥0∞) * ENNReal.ofReal S = ENNReal.ofReal ((‖A‖₊ : ℝ) * S)
        have hA₀ : 0 ≤ (‖A‖₊ : ℝ) := (‖A‖₊).coe_nonneg
        rw [ENNReal.ofReal_mul hA₀, ENNReal.ofReal_coe_nnreal]
  refine ⟨hK.trans (ENNReal.ofReal_le_ofReal hKC),?_,?_⟩
  · intro u hu
    have hS := hSize u hu
    have hL := hLinear u B hu
    refine ⟨hL.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAC hB)),
      hS.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hQC (sq_nonneg B))),?_⟩
    let G' := fun p => finiteCoverChartMap G (u p)
    have hAdd := (cylHolder_add_le α R ((fun _ => K) + A ∘ u) G').trans
      (add_le_add ((cylHolder_add_le α R (fun _ => K) (A ∘ u)).trans (add_le_add hK hL)) hS)
    change cylHolder α R (((fun _ => K) + A ∘ u) + G') ≤ _
    refine hAdd.trans ?_
    rw [← ENNReal.ofReal_add (norm_nonneg K) (mul_nonneg (norm_nonneg A) hB),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hQ (sq_nonneg B))]
    apply ENNReal.ofReal_le_ofReal
    calc
      ‖K‖ + ‖A‖ * B + Q * B ^ 2 ≤ ‖K‖ + (‖A‖ + Q) * B := by
        linarith only [mul_le_mul_of_nonneg_left hB₂ hQ, add_mul ‖A‖ Q B]
      _ ≤ C + C * B := add_le_add hKC
        (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [norm_nonneg K]) hB)
      _ = C * (1 + B) := by rw [mul_add, mul_one]
  · intro u v D hD hu hv huv
    have hS := hDiff u v D hD hu hv huv
    refine ⟨hS.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQC hB) hD)),?_⟩
    let A' := A ∘ fun p => u p - v p
    let G' := fun p => finiteCoverChartMap G (u p) - finiteCoverChartMap G (v p)
    have hEq : (fun p => finiteCoverAngularFlux K L G (u p) -
        finiteCoverAngularFlux K L G (v p)) = A' + G' := by
      funext p i
      simp only [finiteCoverAngularFlux, A', G', Function.comp_apply, A, Pi.add_apply,
        Pi.sub_apply, ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply, map_sub, finiteCoverChartMap]
      abel
    rw [hEq]
    refine ((cylHolder_add_le α R A' G').trans (add_le_add (hLinear _ D huv) hS)).trans ?_
    rw [← ENNReal.ofReal_add (mul_nonneg (norm_nonneg A) hD) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_right ?_ hD
    linarith only [mul_le_mul_of_nonneg_left hB₁ hQ, show C = ‖K‖ + ‖A‖ + Q by rfl, norm_nonneg K]

end Estimates

end
end Schauder.Analyticity
