import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.ChartSobolevSuperposition
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.ChartSobolevCovectorRemainder
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonFiniteCoverAreaCovectors

/-! # Exact realization of an area-covector remainder on angular jet fields -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal Topology

noncomputable section

variable {E P ι : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] {s : ℝ}

/-- A fixed column of the exact chart covector, with its constant and
linear terms removed, has an analytic Sobolev realization for angularly
varying jets. The resulting section has the pointwise physical covector
remainder as its continuous representative on the chart. -/
theorem exists_chartSobolevCovectorRemainder_realization
    (hs : finrank ℝ E < 2 * s) (h₀ : 0 ≤ s) (e : ι → P)
    {r : ℝ} (hr : 0 < r) {J : P → P →L[ℝ] H^{s}(E)} (hJ : AnalyticOnNhd ℝ J (ball 0 r))
    {Ω : Set E} (localCovector : E → P → P →L[ℝ] ℝ)
    (hLocal : ∀ j ∈ ball (0 : P) r, ∀ x ∈ Ω, ∀ w : P,
      (chartBesselPointEvalL hs h₀ x (J j w)).re = localCovector x j w) (w : P) :
    ∃ (δ : ℝ) (G : (ι → H^{s}(E)) → H^{s}(E)), 0 < δ ∧ AnalyticOnNhd ℝ G (ball 0 δ) ∧
      G 0 = 0 ∧ fderiv ℝ G 0 = 0 ∧
      ∀ u ∈ ball (0 : ι → H^{s}(E)) δ, ∀ x ∈ Ω,
        (∀ i, (((chartBesselPointEvalL hs h₀ x (u i)).re : ℝ) : ℂ) =
          chartBesselPointEvalL hs h₀ x (u i)) →
        let j := chartBesselRealJet hs h₀ e u x
        j ∈ ball (0 : P) r ∧
          (chartBesselPointEvalL hs h₀ x (G u)).re =
            (localCovector x j - localCovector x 0 - fderiv ℝ (localCovector x) 0 j) w := by
  let R := chartSobolevCovectorRemainder J
  obtain ⟨t,_,_,_,ht,_,_,_,_,hR₀,hR₁,hR,_,_⟩ := exists_analytic_chartSobolevCovectorRemainder hr hJ
  let ev := ContinuousLinearMap.apply ℝ (H^{s}(E)) w
  let F : P → H^{s}(E) := ev ∘ R
  have hRa : AnalyticAt ℝ R 0 := hR 0 (mem_ball_self ht)
  have hF : AnalyticAt ℝ F 0 := (ev.analyticAt (R 0)).comp hRa
  have hF₀ : F 0 = 0 := (congrArg ev hR₀).trans (map_zero _)
  have hF₁ : fderiv ℝ F 0 = 0 := by
    have h := (ev.hasFDerivAt.comp 0 hRa.differentiableAt.hasFDerivAt).fderiv
    rw [h, show fderiv ℝ R 0 = 0 from hR₁, ContinuousLinearMap.comp_zero]
  obtain ⟨δ,G,hδ,hG,hGzero,hEval⟩ := exists_analytic_chartSobolevSuperposition hs h₀ e hF
  obtain ⟨K,hK,hBound⟩ := exists_norm_chartBesselJet_le hs h₀ e
  let ε := min δ (r / (1 + K))
  have hden : 0 < 1 + K := by positivity
  have hsub : ball (0 : ι → H^{s}(E)) ε ⊆ ball 0 δ := ball_subset_ball (min_le_left _ _)
  refine ⟨ε,G,lt_min hδ (div_pos hr hden),hG.mono hsub,(hGzero hF₀ hF₁).1,
    (hGzero hF₀ hF₁).2,?_⟩
  intro u hu x hx hreal j
  have hu' := (mem_ball_zero_iff.mp hu).trans_le (min_le_right δ (r / (1 + K)))
  have hj : j ∈ ball 0 r := by
    apply mem_ball_zero_iff.mpr
    calc
      ‖j‖ ≤ K * ‖u‖ := hBound u x
      _ ≤ ‖u‖ * (1 + K) := by
        rw [mul_comm K ‖u‖]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)
      _ < r := (lt_div_iff₀ hden).mp hu'
  refine ⟨hj,?_⟩
  rw [hEval u (hsub hu) x hreal]
  exact chartSobolevCovectorRemainder_pointwise hs h₀ hr hJ x (localCovector x)
    (fun j hj w => hLocal j hj x hx w) hj w

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- One angular jet ball works for the physical Gram covectors on a finite
cover. The hypotheses are the analytic covectors and exact chart evaluations
given by the normalized minimal-link family. -/
theorem exists_simonAreaCovectorRemainder_realization_on_cover
    (D : AnnularChartCover A) (v : P → NormalSection Γ) (hk : k = l+1) (m : ℕ)
    (hs : finrank ℝ (Vec l) < 2 * (m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (w : Fin D.count → SimonAreaFirstJet P n d l)
    {r : ℝ} (hr : 0 < r) (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ j ∈ ball (0 : SimonAreaFirstJet P n d l) r,
      ∀ x ∈ ball (D.center i) (D.radius i), ∀ u : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hs (Nat.cast_nonneg m) x (fderiv ℝ (F i) j u)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) j u) :
    ∃ (δ : ℝ) (G : Fin D.count → (ι → H^{(m : ℝ)}(Vec l)) → H^{(m : ℝ)}(Vec l)),
      0 < δ ∧ ∀ i, AnalyticOnNhd ℝ (G i) (ball 0 δ) ∧ G i 0 = 0 ∧ fderiv ℝ (G i) 0 = 0 ∧
        ∀ u ∈ ball (0 : ι → H^{(m : ℝ)}(Vec l)) δ, ∀ x ∈ ball (D.center i) (D.radius i),
          (∀ a, (((chartBesselPointEvalL hs (Nat.cast_nonneg m) x (u a)).re : ℝ) : ℂ) =
            chartBesselPointEvalL hs (Nat.cast_nonneg m) x (u a)) →
          let j := chartBesselRealJet hs (Nat.cast_nonneg m) e u x
          let Jx := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)
          j ∈ ball (0 : SimonAreaFirstJet P n d l) r ∧
            (chartBesselPointEvalL hs (Nat.cast_nonneg m) x (G i u)).re =
              (Jx j - Jx 0 - fderiv ℝ Jx 0 j) (w i) := by
  have hLocal (i : Fin D.count) := exists_chartSobolevCovectorRemainder_realization hs
    (Nat.cast_nonneg m) e hr (hF i)
    (fun x => fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)) (hEval i) (w i)
  choose δ G hδ hG hG0 hG1 hRep using hLocal
  have hCommon : ∀ᶠ u : ι → H^{(m : ℝ)}(Vec l) in 𝓝 0, ∀ i, u ∈ ball 0 (δ i) :=
    eventually_all.2 fun i => ball_mem_nhds 0 (hδ i)
  obtain ⟨ρ,hρ,hSub⟩ := Metric.mem_nhds_iff.mp hCommon
  refine ⟨ρ,G,hρ,fun i => ⟨(hG i).mono (fun u hu => hSub hu i),hG0 i,hG1 i,?_⟩⟩
  intro u hu
  exact hRep i u (hSub hu i)

end

end Schauder.Analyticity
