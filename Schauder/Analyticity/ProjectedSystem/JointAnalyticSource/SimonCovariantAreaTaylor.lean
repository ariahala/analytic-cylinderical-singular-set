import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaCovectorTaylor
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonCovariantHeightDensity

/-! # Pointwise quadratic increments in the normal-connection jet variables -/

namespace Schauder.Analyticity

open Set Filter Asymptotics
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The area density relative to the reference metric, with the normal
covariant derivative of the divided height as the independent angular slot. -/
noncomputable def simonCovariantAreaFirstJetDensity (A : LinkAtlas l Γ) (v : E → NormalSection Γ)
    (hk : k = l+1) (i : Fin A.count) (x : Vec l) (j : SimonAreaFirstJet E n d l) : ℝ :=
  simonCovariantHeightJetDensity A v hk i x j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 j.2.2.2.2.2 /
    Real.sqrt (linkChartMetric (A.param i) x).det

attribute [local fun_prop] analyticAt_fst analyticAt_snd

set_option synthInstance.maxHeartbeats 90000 in
/-- At each angular point the density is analytic jointly in the independent
model slots with the normal connection as angular derivative. -/
theorem analyticAt_simonCovariantAreaFirstJetDensity_zero
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {U : Set E} (hU : IsOpen U) (h₀ : (0:E) ∈ U)
    (height : U → SmoothNormalSection A) (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (hv₀ : v 0 = 0) (n : ℕ) (hk : k = l+1) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hHeight : analyticNormalSectionJetsOnChart A U height i K)
    (hTransport : analyticNormalSectionPolarTransportJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) :
    AnalyticAt ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x) 0 := by
  let L := (fderiv ℝ (fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection) x).flip
  have hcor : AnalyticAt ℝ (fun j : SimonAreaFirstJet E n d l => L j.2.2.2.1 + j.2.2.2.2.2) 0 :=
    ((L.analyticAt _).comp (by fun_prop : AnalyticAt ℝ (fun j : SimonAreaFirstJet E n d l => j.2.2.2.1) 0)).add (by fun_prop)
  have h := analyticAt_simonSliceEuclideanJetDensity (Z := SimonAreaFirstJet E n d l) (n := n)
    hsphere hU height v hv hk i hK hsrc hHeight hTransport hx (z := 0)
    (β := fun j => j.1) (a := fun j => j.2.1) (t := fun j => j.2.2.1)
    (q := fun j => j.2.2.2.1) (h := fun j => j.2.2.2.2.1) (w := fun j => L j.2.2.2.1 + j.2.2.2.2.2)
    h₀ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hcor
    (by
      change 0 < (Matrix.gram ℝ (simonSliceEuclideanJetFrame A v hk i x (0 : E)
        (0 : Point n →L[ℝ] Vec d) 0 0 0 (L 0 + 0))).det
      rw [map_zero, add_zero]
      exact det_gram_simonSliceEuclideanJetFrame_zero_pos hsphere v hv₀ n hk i (hsrc hx))
  exact h.div analyticAt_const (Real.sqrt_pos.mpr (A.posDef_chartMetric (hsrc hx)).det_pos).ne'


/-- The full area covector in normal-connection variables has a two-jet
Taylor estimate at the model, with the model Hessian supplying the linear term. -/
theorem simonCovariantAreaCovector_taylorIncrement
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {U : Set E} (hU : IsOpen U) (h₀ : (0:E) ∈ U)
    (height : U → SmoothNormalSection A) (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (hv₀ : v 0 = 0) (n : ℕ) (hk : k = l+1) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hHeight : analyticNormalSectionJetsOnChart A U height i K)
    (hTransport : analyticNormalSectionPolarTransportJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) :
    let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
    (fun z : SimonAreaFirstJet E n d l × SimonAreaFirstJet E n d l => J z.1-J z.2-fderiv ℝ J 0 (z.1-z.2))
      =O[𝓝 (0,0)] (fun z => ‖z‖ * ‖z.1-z.2‖) :=
  analyticAt_simonTaylorIncrement (analyticAt_simonCovariantAreaFirstJetDensity_zero hsphere hU h₀ height v hv hv₀ n hk i
    hK hsrc hHeight hTransport hx).fderiv

set_option maxHeartbeats 700000 in
/-- At a fixed angular point the nonlinear remainder of the covariant area
current has Lipschitz constant proportional to the jet size on a small ball. -/
theorem exists_covariantAreaCovector_taylorIncrement_bound
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {U : Set E} (hU : IsOpen U) (h₀ : (0:E) ∈ U)
    (height : U → SmoothNormalSection A) (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (hv₀ : v 0 = 0) (n : ℕ) (hk : k = l+1) (i : Fin A.count) {K : Set (Vec l)}
    (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hHeight : analyticNormalSectionJetsOnChart A U height i K)
    (hTransport : analyticNormalSectionPolarTransportJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) :
    let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
    let R := fun a => J a - J 0 - fderiv ℝ J 0 a
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∀ a b : SimonAreaFirstJet E n d l,
      ‖a‖ < ρ → ‖b‖ < ρ → ‖R a - R b‖ ≤ C * max ‖a‖ ‖b‖ * ‖a-b‖ := by
  intro J
  exact exists_ball_taylorRemainder_increment_bound J (simonCovariantAreaCovector_taylorIncrement hsphere hU h₀ height v hv hv₀ n hk i
    hK hsrc hHeight hTransport hx)

end Schauder.Analyticity
