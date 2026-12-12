import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxOnCover
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxGeometry
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxInputs
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

/-! # The physical angular flux in Proposition 2.9 -/

namespace Schauder.Analyticity

open Metric Set Module
open scoped ENNReal NNReal BesselPotentialSpace

open private norm_le_of_cylHolder_le_at from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

/-- Mixed bounds and exact component values for the full angular flux and its
nonlinear remainder on one specified physical slice. -/
def SimonPhysicalSlice.HasAngularFluxEstimate
    {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
    {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
    {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
    {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
    (S : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hk : k=l+1) (s : ℕ)
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) (α : ℝ≥0) (B₁ B₂ : ℝ) : Prop :=
  ∃ full rem : Point n → SimonFluxChartOutputs D (s+1),
        cylHolder α (τ/16) full ≤ ENNReal.ofReal B₁ ∧
        cylHolder α (τ/16) rem ≤ ENNReal.ofReal B₂ ∧
        ∀ p ∈ cylinder n (τ/16), ∀ i a b x, x ∈ closedBall (D.center i) (D.radius i) →
          let j := S.realizedCovariantAreaFirstJet (D.index i) p x
          let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk (D.index i) x)
          (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (full p i (a,b))).re =
              simonAngularFluxComponent A (D.index i) x (J j) a b ∧
          (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (rem p i (a,b))).re =
              simonAngularFluxComponent A (D.index i) x (J j - J 0 - fderiv ℝ J 0 j) a b

/-- Uniform order `s+1` control of the angular coefficient of a physical variation.
The constants precede the choice of slice, radius, error and frozen data. The full and
Taylor-subtracted representatives have their actual physical values on all closed cores. -/
def HasPhysicalAngularFluxBound (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hk : k = l+1) (n s : ℕ)
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) : Prop :=
  ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
      {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
      (S : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
      (_ : 0 < τ) (_ : τ ≤ 1) {α : ℝ≥0} (_ : (α : ℝ) ≤ σ) (_ : σ ≤ 1)
      (_ : 0 ≤ ε) (_ : 0 ≤ C) (_ : ∀ j, 0 ≤ Cs j) {F : ℝ} (_ : 0 ≤ F)
      {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
      (_ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
      (_ : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε)),
      let B := (18*(C+Cs s)+3*F)*ε
      B < δ → S.HasAngularFluxEstimate D hk s hm α (K*B) (K*B^2)

private theorem exists_fluxInputScale {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X →L[ℝ] Y) :
    ∃ L : ℝ, 0 < L ∧ ∀ {N : ℕ} (α : ℝ≥0) (R B : ℝ) (f : Point N → X), 0 ≤ B →
      cylHolder α R f ≤ 5 * ENNReal.ofReal B →
      cylHolder α R (fun p => T (f p)) ≤ ENNReal.ofReal (L*B) := by
  refine ⟨max 1 (‖T‖ * 5),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro N α R B f hB hf
  refine (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R f).trans ?_
  calc
    _ ≤ (‖T‖₊ : ℝ≥0∞) * (5 * ENNReal.ofReal B) := mul_le_mul_right hf _
    _ = ENNReal.ofReal ((‖T‖ * 5) * B) := by
      change (‖T‖₊ : ℝ≥0∞) * (5 * ENNReal.ofReal B) = ENNReal.ofReal (((‖T‖₊ : ℝ) * 5) * B)
      rw [mul_assoc, ENNReal.ofReal_mul (‖T‖₊).coe_nonneg,
        ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_coe_nnreal]
      norm_num
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)

set_option maxHeartbeats 4300000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 5 in
/-- Apply the chart estimate to the actual normalized first jet of the Simon slice. -/
theorem hasPhysicalAngularFluxBound_of_chartEstimate (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hk : k = l+1) (s n : ℕ) (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    {b₀ : ℕ} (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ a, simonFluxJetCoordinates e z a • ξ a = z)
    (H : SimonAngularFluxEstimate D v hk hm ξ) : HasPhysicalAngularFluxBound D hsphere v hk n s hm := by
  let T := D.angularFluxInputCLM hsphere k n s e hm
  obtain ⟨L,hL,hT⟩ := exists_fluxInputScale (X := SimonFluxSobolevInput A k n s)
    (Y := Fin D.count → SimonFluxCoordinate b₀ n d l → H^{((s+1 : ℕ) : ℝ)}(Vec l)) T
  let K := max (H.bound * L) (H.bound * L^2)
  refine ⟨K,(mul_nonneg H.bound_nonneg hL.le).trans (le_max_left _ _),
    H.radius/L,div_pos H.radius_pos hL,?_⟩
  intro chart M Φ b bounds σ τ ε R C Cs q S hτ hτ₁ α hασ hσ₁ hε hC hCs F hF χ hχ hf B hSmall
  let u := fun p : Point n => T (S.fluxSobolevInput s p)
  have hB : 0 ≤ B := mul_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (add_nonneg hC (hCs s))) (mul_nonneg (by norm_num) hF)) hε
  have hLB := mul_nonneg hL.le hB
  have hRange : L*B < H.radius := (mul_comm L B).trans_lt ((lt_div_iff₀ hL).mp hSmall)
  have hRaw := S.cylHolder_fluxSobolevInput s hτ hτ₁ hασ hσ₁ hε hC hCs hF hχ hf
  have hu : cylHolder α (τ/16) u ≤ ENNReal.ofReal (L*B) :=
    hT α (τ/16) B (S.fluxSobolevInput s) hB hRaw
  have hz := H.size α (τ/16) (L*B) hLB hRange u hu
  refine ⟨fun p => H.full (u p),fun p => H.remainder (u p),hz.1.trans ?_,hz.2.trans ?_,?_⟩
  · apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg B)
  · intro p hp i a b' x hx j J
    have he t := S.angularFluxInputCLM_eval D s e hm hτ hχ hp i hx t
    have hreal t : ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u p i t)).re : ℂ) =
        chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u p i t) := by
      change ((_ : ℂ).re : ℂ) = chartBesselPointEvalL hm _ x (T (S.fluxSobolevInput s p) i t)
      rw [he t,Complex.ofReal_re]
    have hjet : chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ (u p i) x = j := by
      unfold chartBesselRealJet
      change (∑ t, (chartBesselPointEvalL hm _ x (T (S.fluxSobolevInput s p) i t)).re • ξ t) = j
      exact (Finset.sum_congr rfl fun t _ => congrArg (· • ξ t) (congrArg Complex.re (he t))).trans (hξ j)
    have hh := H.pointwise (u p) ((norm_le_of_cylHolder_le_at hLB hu hp).trans_lt hRange) i a b' x hx hreal
    simpa only [hjet] using hh

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 5 in
/-- The normalized family, its agreement with every Simon normalized chart, and the
physical angular flux estimate at Sobolev order `s+1` all come from the same geometry. -/
theorem exists_normalizedFamily_physicalAngularFluxBound (C : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1) (hmin : is_minimal_spherical_link A)
    {β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β < 1) (hint : DegreeOneIntegrable A k)
    (n s : ℕ) (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C β) (ρ : ℝ) (D : AnnularChartCover A),
      let v := fun b => holderHeightSection C (V b)
      0 < ρ ∧ (∀ b ∈ ball 0 ρ, holderHeightDegreeOneL C hβ₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
      (∀ chart : NormalizedLinkChart A k, ∃ O : Set E, IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧
        O ⊆ ball 0 ρ ∧ ∀ b : chart.domain, b.val ∈ O → (chart.height b).val = v b.val) ∧
      HasPhysicalAngularFluxBound D hsphere v hk n s hm := by
  intro E
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨V,ρ,D,r,F,hρ,hv,hMin,hAlign,hr,hF,hEval⟩ :=
    exists_normalizedFamily_closedCoreAreaCovectors C hsphere hk hmin hβ hβ₁ hint (s+1) n hm
  let v (b : E) := holderHeightSection C (V b)
  obtain ⟨H⟩ := exists_simonAngularFluxEstimate_of_areaLift D hsphere v hv hk (s+1) hm ξ hr F hF hEval
  exact ⟨V,ρ,D,hρ,hMin,hAlign,hasPhysicalAngularFluxBound_of_chartEstimate D hsphere v hk s n hm e ξ hξ H⟩

end

end Schauder.Analyticity
