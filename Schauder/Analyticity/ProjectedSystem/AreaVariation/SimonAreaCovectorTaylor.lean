import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanJetDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelDensity

/-! # The pointwise Taylor remainder of the area covector at the model jet -/

namespace Schauder.Analyticity

open Set Filter Asymptotics
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Independent slots of the area density in one angular chart. In order
these are the label, center gradient, scaled label gradient, divided height,
base height gradient, and angular gradient of the divided height. -/
abbrev SimonAreaFirstJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n d l : ℕ) :=
  E × (Point n →L[ℝ] Vec d) × (Point n →L[ℝ] E) × Vec d × (Point n →L[ℝ] Vec d) × (Vec l →L[ℝ] Vec d)

/-- The Gram density in independent first-jet variables relative to the
Riemannian density of the reference angular chart. -/
noncomputable def simonAreaFirstJetDensity (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (hk : k = l+1) (i : Fin A.count) (x : Vec l) (j : SimonAreaFirstJet E n d l) : ℝ :=
  simonSliceEuclideanJetDensity A v hk i x j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2 /
    Real.sqrt (linkChartMetric (A.param i) x).det

theorem simonAreaFirstJetDensity_zero (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : E → NormalSection Γ)
    (hv₀ : v 0 = 0) (n : ℕ) (hk : k = l+1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    simonAreaFirstJetDensity (n := n) A v hk i x 0 = 1 :=
  simonSliceEuclideanJetDensity_zero_div_linkChartDensity hsphere v hv₀ n hk i hx

attribute [local fun_prop] analyticAt_fst analyticAt_snd

set_option synthInstance.maxHeartbeats 90000 in
/-- At the reference cone, the density is analytic in all independent slot
variables together. -/
theorem analyticAt_simonAreaFirstJetDensity_zero
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {U : Set E} (hU : IsOpen U) (h₀ : (0:E) ∈ U)
    (height : U → SmoothNormalSection A) (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (hv₀ : v 0 = 0) (n : ℕ) (hk : k = l+1) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hHeight : analyticNormalSectionJetsOnChart A U height i K)
    (hTransport : analyticNormalSectionPolarTransportJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) :
    AnalyticAt ℝ (simonAreaFirstJetDensity (n := n) A v hk i x) 0 := by
  have h := analyticAt_simonSliceEuclideanJetDensity (Z := SimonAreaFirstJet E n d l) (n := n)
    hsphere hU height v hv hk i hK hsrc hHeight hTransport hx (z := 0)
    (β := fun j => j.1) (a := fun j => j.2.1) (t := fun j => j.2.2.1)
    (q := fun j => j.2.2.2.1) (h := fun j => j.2.2.2.2.1) (w := fun j => j.2.2.2.2.2)
    h₀ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (det_gram_simonSliceEuclideanJetFrame_zero_pos hsphere v hv₀ n hk i (hsrc hx))
  exact h.div analyticAt_const (Real.sqrt_pos.mpr (A.posDef_chartMetric (hsrc hx)).det_pos).ne'

/-- The first-order Taylor remainder of an analytic map has quadratic two-point increments near zero. -/
theorem analyticAt_simonTaylorIncrement {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X → Y} (hf : AnalyticAt ℝ f 0) :
    (fun z : X × X => f z.1 - f z.2 - fderiv ℝ f 0 (z.1-z.2)) =O[𝓝 (0,0)]
      (fun z => ‖z‖ * ‖z.1-z.2‖) := by
  obtain ⟨p,hp⟩ := hf
  simpa only [hp.fderiv_eq, continuousMultilinearCurryFin1_apply, Fin.snoc_zero, ← Prod.zero_eq_mk, sub_zero] using
    hp.isBigO_image_sub_norm_mul_norm_sub

/-- The area covector minus its model linearization has a quadratic
increment estimate in the independent jets. With one jet zero it gives the
pointwise quadratic bound. With two different jets it controls differences. -/
theorem simonAreaCovector_taylorIncrement
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {U : Set E} (hU : IsOpen U) (h₀ : (0:E) ∈ U)
    (height : U → SmoothNormalSection A) (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (hv₀ : v 0 = 0) (n : ℕ) (hk : k = l+1) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hHeight : analyticNormalSectionJetsOnChart A U height i K)
    (hTransport : analyticNormalSectionPolarTransportJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) :
    let J := fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x)
    (fun z : SimonAreaFirstJet E n d l × SimonAreaFirstJet E n d l => J z.1-J z.2-fderiv ℝ J 0 (z.1-z.2))
      =O[𝓝 (0,0)] (fun z => ‖z‖ * ‖z.1-z.2‖) :=
  analyticAt_simonTaylorIncrement (analyticAt_simonAreaFirstJetDensity_zero hsphere hU h₀ height v hv hv₀ n hk i
    hK hsrc hHeight hTransport hx).fderiv

/-- An increment estimate for a differentiable linearization gives a uniform
two-point bound on a sufficiently small ball around the origin. -/
theorem exists_ball_taylorRemainder_increment_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : X → Y) (h : (fun z : X × X => J z.1 - J z.2 - fderiv ℝ J 0 (z.1-z.2))
      =O[𝓝 (0,0)] (fun z => ‖z‖ * ‖z.1-z.2‖)) :
    let R := fun a => J a - J 0 - fderiv ℝ J 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ a b : X,
      ‖a‖ < ρ → ‖b‖ < ρ → ‖R a - R b‖ ≤ C * max ‖a‖ ‖b‖ * ‖a-b‖ := by
  intro R
  obtain ⟨C,hC⟩ := isBigO_iff.mp h
  obtain ⟨ρ,hρ,hsmall⟩ := Metric.mem_nhds_iff.mp hC
  refine ⟨max C 0, le_max_right _ _, ρ, hρ, ?_⟩
  intro a b ha hb
  have hpair : (a,b) ∈ Metric.ball (0,0) ρ := by
    simpa only [Metric.mem_ball, ← Prod.zero_eq_mk, dist_zero_right, Prod.norm_def, max_lt_iff] using And.intro ha hb
  have hbound := hsmall hpair
  change ‖J a - J b - fderiv ℝ J 0 (a-b)‖ ≤ C * ‖‖(a,b)‖ * ‖a-b‖‖ at hbound
  have he : R a - R b = J a - J b - fderiv ℝ J 0 (a-b) := by
    dsimp only [R]
    rw [map_sub]
    abel
  rw [he]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)), Prod.norm_def,
    ← mul_assoc] at hbound
  refine hbound.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (le_max_of_le_left (norm_nonneg a))) (norm_nonneg _)

set_option maxHeartbeats 700000 in
/-- On a ball of independent jets, the quadratic covector remainder has a
Lipschitz constant proportional to the larger jet norm. The constants are
local to the angular chart point. -/
theorem exists_areaCovector_taylorIncrement_bound
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {U : Set E} (hU : IsOpen U) (h₀ : (0:E) ∈ U)
    (height : U → SmoothNormalSection A) (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (hv₀ : v 0 = 0) (n : ℕ) (hk : k = l+1) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hHeight : analyticNormalSectionJetsOnChart A U height i K)
    (hTransport : analyticNormalSectionPolarTransportJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) :
    let J := fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x)
    let R := fun a => J a - J 0 - fderiv ℝ J 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ a b : SimonAreaFirstJet E n d l,
      ‖a‖ < ρ → ‖b‖ < ρ → ‖R a - R b‖ ≤ C * max ‖a‖ ‖b‖ * ‖a-b‖ := by
  intro J
  exact exists_ball_taylorRemainder_increment_bound J (simonAreaCovector_taylorIncrement hsphere hU h₀ height v hv hv₀ n hk i
    hK hsrc hHeight hTransport hx)

end Schauder.Analyticity
