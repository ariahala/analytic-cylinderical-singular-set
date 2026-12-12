import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointRealization
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointOnChart
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointUniqueness
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFlux
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularAdjointPairing

/-! # The intrinsic angular adjoint in the physical high-mode equation -/

namespace Schauder.Analyticity

open Metric Module Set MeasureTheory
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The defining pairing of the formal adjoint of the angular area flux
on the reference normal bundle. It is tested on every smooth normal section. -/
def SimonPhysicalSlice.IsNormalAngularAdjoint (D : AnnularChartCover A) (hk : k=l+1)
    (p : Point n) (adj : C(Γ,Vec d)) : Prop :=
  (∀ θ, adj θ ∈ sphericalNormalFiber Γ θ) ∧
  ∀ u : SmoothNormalSection A,
    (∫ θ, P.intrinsicHeightAngularPairing D hk u p θ ∂A.riemannianVolume) =
      ∫ θ, ⟪adj θ,(u.val θ).val⟫_ℝ ∂A.riemannianVolume

/-- The intrinsic adjoint is independent of the chart representatives and
partition used to compute it. -/
theorem SimonPhysicalSlice.IsNormalAngularAdjoint.unique {D : AnnularChartCover A}
    {hk : k = l+1} {p : Point n} {V W : C(Γ,Vec d)}
    (hV : P.IsNormalAngularAdjoint D hk p V) (hW : P.IsNormalAngularAdjoint D hk p W) : V = W :=
  eq_normalFields_of_integral_tests A hsphere V W hV.1 hW.1 fun u => (hV.2 u).symm.trans (hW.2 u)

/-- The uncut local formula for the intrinsic angular adjoint. Its divergence
differentiates the physical, volume-weighted flux components on this chart. -/
def SimonPhysicalSlice.normalAngularAdjointChartValue
    (hk : k=l+1) (i : Fin A.count) (p : Point n) (x : Vec l) : Vec d :=
  let F (b : Fin d) (a : Fin l) (y : Vec l) := simonAngularFluxComponent A i y
    (fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i y) (P.realizedCovariantAreaFirstJet i p y)) a b
  let div : Vec d := ∑ b, (∑ a, lineDeriv ℝ (F b a) x (EuclideanSpace.single a 1)) • EuclideanSpace.single b 1
  Neg.neg ((Real.sqrt (linkChartMetric (A.param i) x).det)⁻¹ •
    (sphericalNormalFiber Γ (A.param i x)).starProjection div)

/-- One set of physical flux representatives on the positive cylinder, their
normal adjoint, and the signed contribution of its high projection to the
scaled Euler equation. The embedding and flux can use different covers. -/
def SimonPhysicalSlice.HasHighEquationAngularAdjoint (D₀ D : AnnularChartCover A) (hk : k=l+1)
    (s : ℕ) (hs : finrank ℝ (Vec l) < 2*(s : ℝ))
    (hm : finrank ℝ (Vec l) < 2*((s : ℝ)+1)) : Prop :=
  ∃ f : Point n → Fin D.count → Fin d → Fin l → H^{(s : ℝ)+1}(Vec l),
    ∀ p ∈ cylinder n (τ/16),
      (∀ i b a x, x ∈ closedBall (D.center i) (D.radius i) →
        (chartBesselPointEvalL hm (by positivity) x (f p i b a)).re =
          simonAngularFluxComponent A (D.index i) x
            (fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)
              (P.realizedCovariantAreaFirstJet (D.index i) p x)) a b) ∧
      ∃ adj : C(Γ,Vec d), P.IsNormalAngularAdjoint D₀ hk p adj ∧
        (∀ θ, adj θ = -∑ i, D.angularDivergencePiece i (D.angularAdjointPartition i)
          (angularFluxDivergenceVector hs (Nat.cast_nonneg s) (f p i)) θ) ∧
        (∀ i x, x ∈ ball (D.center i) (D.radius i) →
          adj (A.param (D.index i) x) = P.normalAngularAdjointChartValue hk (D.index i) p x) ∧
        ∀ u : SmoothNormalSection A, is_high_link_section A k (smoothLinkSobolev A hsphere 0 u) →
          let C := P.intrinsicNormalHeightCoefficient D₀ hk u
          (l : ℝ)*C (0 : Fin (n+1)).succ p + p.1*∑ j : Fin (n+1), dirDeriv (coordDir n j) (C j.succ) p
            - (∫ θ, P.intrinsicHeightValuePairing D₀ hk u p θ ∂A.riemannianVolume)
            - ⟪linkHighProjection A k (linkContinuousJetL A adj),(smoothLinkSobolev A hsphere 0 u).val⟫_ℝ = 0

variable {P} {D₀ D : AnnularChartCover A} {smallness distortion : ℝ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- The adjoint fields constructed using different covers coincide at each positive base point. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.normalAngularAdjoint_eq_of_cover
    (E : P.EmbeddedRegularSlice D₀ smallness distortion) (D₁ D₂ : AnnularChartCover A) (hk : k=l+1)
    (p : SimonAnnularCenter n τ) (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U) {V W : C(Γ,Vec d)}
    (hV : P.IsNormalAngularAdjoint D₁ hk p.val V) (hW : P.IsNormalAngularAdjoint D₂ hk p.val W) : V = W := by
  apply eq_normalFields_of_integral_tests A hsphere V W hV.1 hW.1
  intro u
  rw [← hV.2 u, ← hW.2 u, E.intrinsicHeightAngularPairing_eq_of_cover D₁ D₂ hk p hU hg hb u]

private def reindexAngularFlux {r t : ℝ} (h : r = t) (w : H^{r}(Vec l)) : H^{t}(Vec l) := h ▸ w

private theorem reindexAngularFlux_eval {r t : ℝ} (h : r = t)
    (hr : finrank ℝ (Vec l) < 2*r) (hr₀ : 0 ≤ r) (ht : finrank ℝ (Vec l) < 2*t) (ht₀ : 0 ≤ t)
    (x : Vec l) (w : H^{r}(Vec l)) :
    (chartBesselPointEvalL ht ht₀ x (reindexAngularFlux h w)).re = (chartBesselPointEvalL hr hr₀ x w).re := by
  subst t
  rfl

/-- The full physical flux provides component representatives at the Sobolev
order used by chart divergence, on every closed core of the flux cover. -/
theorem SimonPhysicalSlice.HasAngularFluxEstimate.exists_angularAdjointRepresentatives (D : AnnularChartCover A) (hk : k=l+1) (s : ℕ)
    (hm : finrank ℝ (Vec l) < 2*((s+1 : ℕ) : ℝ)) {α : ℝ≥0} {B₁ B₂ : ℝ}
    (H : P.HasAngularFluxEstimate D hk s hm α B₁ B₂) :
    ∃ f : Point n → Fin D.count → Fin d → Fin l → H^{(s : ℝ)+1}(Vec l),
      ∀ p ∈ cylinder n (τ/16), ∀ i b a x, x ∈ closedBall (D.center i) (D.radius i) →
        (chartBesselPointEvalL (by simpa only [Nat.cast_add,Nat.cast_one] using hm) (by positivity) x (f p i b a)).re =
        simonAngularFluxComponent A (D.index i) x
          (fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)
            (P.realizedCovariantAreaFirstJet (D.index i) p x)) a b := by
  have hm' : finrank ℝ (Vec l) < 2*((s : ℝ)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using hm
  have h₁ : 0 ≤ (s : ℝ)+1 := by positivity
  obtain ⟨full,_,_,_,hpoint⟩ := H
  have hcast : ((s+1 : ℕ) : ℝ) = (s : ℝ)+1 := by push_cast; rfl
  let f (p : Point n) (i : Fin D.count) (b : Fin d) (a : Fin l) :=
    reindexAngularFlux hcast (full p i (a,b))
  have hclosed p (hp : p ∈ cylinder n (τ/16)) i b a x (hx : x ∈ closedBall (D.center i) (D.radius i)) :=
    (reindexAngularFlux_eval hcast hm (Nat.cast_nonneg (s+1)) hm' h₁ x (full p i (a,b))).trans
      (hpoint p hp i a b x hx).1
  exact ⟨f,hclosed⟩

set_option maxHeartbeats 2100000 in
set_option synthInstance.maxHeartbeats 130000 in
set_option cleanup.letToHave false in
/-- The chart divergence of the actual physical flux represents the intrinsic
normal adjoint, and its negative high projection occurs in the stationary balance. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.highEquationAngularAdjoint_of_flux
    (E : P.EmbeddedRegularSlice D₀ smallness distortion) (hM : IsMultiplicityOneStationary (k+n) M)
    (hk : k=l+1) (hU : IsOpen U) (hg : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) (hτ : 0 < τ)
    (s : ℕ) (hs : finrank ℝ (Vec l) < 2*(s : ℝ)) (hm : finrank ℝ (Vec l) < 2*((s+1 : ℕ) : ℝ))
    {α : ℝ≥0} {B₁ B₂ : ℝ} (H : P.HasAngularFluxEstimate D hk s hm α B₁ B₂) :
    P.HasHighEquationAngularAdjoint D₀ D hk s hs (by simpa only [Nat.cast_add,Nat.cast_one] using hm) := by
  have hm' : finrank ℝ (Vec l) < 2*((s : ℝ)+1) := by simpa only [Nat.cast_add,Nat.cast_one] using hm
  have h₁ : 0 ≤ (s : ℝ)+1 := by positivity
  obtain ⟨f,hclosed⟩ := H.exists_angularAdjointRepresentatives D hk s hm
  refine ⟨f,?_⟩
  intro p hp
  have hp' : p ∈ Ioo (0:ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ :=
    ⟨hp.1,ball_subset_ball (by linarith only [hτ]) hp.2⟩
  let c : SimonAnnularCenter n τ := ⟨p,hp'⟩
  let W (u : SmoothNormalSection A) := P.intrinsicHeightAngularPairing D₀ hk u p
  have hrep i b a x (hx : x ∈ ball (D.center i) (D.radius i)) :=
    hclosed p hp i b a x (ball_subset_closedBall hx)
  have hW := E.intrinsicHeightAngularPairing_chartDensity_bessel D D₀ hk c hU hg hb hm' h₁ (f p) hrep
  obtain ⟨adj,hformula,hn,hadj⟩ := D.exists_normalAngularAdjoint hsphere hs (Nat.cast_nonneg s) hm' h₁ W (f p) hW
  refine ⟨hclosed p hp,adj,⟨hn,hadj⟩,hformula,?_,?_⟩
  · intro i x hx
    have hlocal := normalAdjoint_eq_chartDivergence D hsphere hs (Nat.cast_nonneg s) hm' h₁
      W (f p) hW adj hn (fun u => (hadj u).symm) i hx
    let F (b : Fin d) (a : Fin l) (y : Vec l) := simonAngularFluxComponent A (D.index i) y
      (fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) y)
        (P.realizedCovariantAreaFirstJet (D.index i) p y)) a b
    have hd (b : Fin d) := angularFluxDivergenceVector_apply_eq_lineDeriv hs (Nat.cast_nonneg s)
      hm' h₁ (f p i) F isOpen_ball hx (fun b a y hy => hrep i b a y hy) b
    dsimp only at hlocal
    unfold SimonPhysicalSlice.normalAngularAdjointChartValue
    apply hlocal.trans
    exact congrArg (fun z : Vec d => -((Real.sqrt (linkChartMetric (A.param (D.index i)) x).det)⁻¹ •
      (sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection z))
      (Finset.sum_congr rfl fun b _ => congrArg (· • EuclideanSpace.single b 1) (hd b))
  intro u hu
  have heq := E.scaled_intrinsicHighHeightEquation hM hk c hU hg hb u hu c
  dsimp only at heq
  rw [E.intrinsicNormalHeightCoefficient_zero_eq_integral_value_add_angular hk c hU hg hb u] at heq
  rw [inner_linkHighProjection_normalField hsphere k adj u hu, ← hadj u]
  change _ - _ - (∫ θ, W u θ ∂A.riemannianVolume) = 0
  exact sub_eq_zero.mpr ((sub_eq_iff_eq_add).mpr (heq.trans (add_comm _ _)))

end
end Schauder.Analyticity
