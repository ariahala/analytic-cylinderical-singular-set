import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiLinearization
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiNamedNormalization

/-! # The signed degree-one source in the projected minimal-submanifold system -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)}

/-- Recover the degree-one Euler vector from the area balance after removing
its radial weight. The tests use the normalized degree-one inner product. -/
def simonDegreeOneEuler (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) : linkDegreeOneSubspace A k :=
  letI := finiteDimensional_linkDegreeOneSubspace A hs k
  simonJacobiCurrentVector fun u =>
    simonPhysicalTestedBalance A D v hk a b H 0 u 0 p / p.1 ^ (k - 1)

/-- The degree-one source is the scaled linear operator minus the physical
Euler expression of the input triple. It is defined before imposing stationarity. -/
def simonDegreeOneSource (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) : linkDegreeOneSubspace A k :=
  p.1 ^ 2 • degreeOneOp k b p - simonDegreeOneEuler A hs D v hk a b H p

open private dirDeriv_clm_comp from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen

private theorem degreeOneOp_clm_comp {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (G : E →L[ℝ] F) (b : Point n → E)
    (hb : ContDiff ℝ 2 b) : degreeOneOp k (G ∘ b) = G ∘ degreeOneOp k b := by
  have hd (u : Point n) : ContDiff ℝ 1 (dirDeriv u b) :=
    (hb.fderiv_right (by norm_num)).clm_apply contDiff_const
  have hFirst := dirDeriv_clm_comp G b (hb.differentiable (by norm_num))
  have hSecond (u : Point n) :=
    dirDeriv_clm_comp G (dirDeriv u b) ((hd u).differentiable one_ne_zero) u
  funext p
  simp only [degreeOneOp, hFirst, hSecond, Function.comp_apply, map_add, map_smul, map_sum]

section Model

variable [CompactSpace Γ] {A : LinkAtlas l Γ} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {U : Set (linkDegreeOneSubspace A k)}
  {K : Set (Point n)}

/-- At the model, the first derivative of the signed source vanishes along
every admissible smooth compact variation at a positive base point. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_degreeOneSource_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkl : k = l + 1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (p : Point n) (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball 0 R) :
    HasDerivAt (fun t : ℝ => simonDegreeOneSource A hs D v hkl
      (t • u.translation) (t • u.label) (t • u.field) p) 0 0 := by
  let X := p.1 ^ 2 • degreeOneOp k u.label p
  have hEuler : HasDerivAt (fun t : ℝ => simonDegreeOneEuler A hs D v hkl
      (t • u.translation) (t • u.label) (t • u.field) p) X 0 :=
    (hg.hasDerivAt_normalizedPhysicalLowBalances hU h₀ hv hcone hk hkl R hK hKR D u p hp).2
  have hLinear (t : ℝ) : degreeOneOp k (t • u.label) p = t • degreeOneOp k u.label p :=
    congrFun (degreeOneOp_clm_comp (k := k)
      (t • ContinuousLinearMap.id ℝ ↥(linkDegreeOneSubspace A k)) u.label
      (u.smoothLabel.of_le (by simp))) p
  have hModel : HasDerivAt (fun t : ℝ => t • X) X 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const X
  have hSource := hModel.sub hEuler
  rw [sub_self] at hSource
  simpa only [simonDegreeOneSource, hLinear, smul_comm (p.1 ^ 2), X, Pi.sub_apply] using! hSource

end Model

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
  {b : Vec n → chart.domain} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- Dividing the tested degree-one balance by its physical radial weight
recovers the scaled divergence of the intrinsic label-gradient current
minus the intrinsic label-value source. -/
theorem physicalTestedDegreeOneBalance_eq_scaled_intrinsicDegreeOneBalance
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) (u : linkDegreeOneSubspace A k) :
    simonPhysicalTestedBalance A D v hk (fun y => (P.gauge y).1)
        (fun y => (P.gauge y).2) P.height 0 u 0 p.val / p.val.1^(k-1) =
      (k : ℝ) * P.intrinsicDegreeOneCurrent D hk u 0 p.val +
        p.val.1 * ∑ j, dirDeriv (coordDir n j) (P.intrinsicDegreeOneCurrent D hk u j) p.val -
        P.intrinsicDegreeOneSource D hk u p.val := by
  let C c := simonPhysicalAmplitudeCoefficient A D v hk (fun y => (P.gauge y).1)
    (fun y => (P.gauge y).2) P.height 0 u 0 c
  let B := P.intrinsicDegreeOneCurrent D hk u
  let S := P.intrinsicDegreeOneSource D hk u
  have hC (z : SimonAnnularCenter n τ) (j : Fin (n+1)) :
      C 0 z.val = z.val.1^l * S z.val ∧ C j.succ z.val = z.val.1^k * B j z.val :=
    let h := E.physicalAmplitudeCoefficient_eq_intrinsicModes hk hU hg hb z 0 u
      (SimonCompactJacobiTest.zeroSection A) j
    ⟨h.2.2.1, h.2.2.2.1⟩
  have hj (j : Fin (n+1)) : C j.succ =ᶠ[𝓝 p.val] (fun z => z.1^k * B j z) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds p.property] with z hz
    exact (hC ⟨z,hz⟩ j).2
  have hderiv (j : Fin (n+1)) : dirDeriv (coordDir n j) (C j.succ) p.val =
      dirDeriv (coordDir n j) (fun z => z.1^k * B j z) p.val :=
    congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j)) (hj j).fderiv_eq
  have hr : p.val.1 ≠ 0 := p.property.1.1.ne'
  have he : k - 1 = l := by omega
  have hrpow : p.val.1 * p.val.1 ^ l = p.val.1 ^ k := by rw [hk, pow_succ']
  have hdiv := radial_mul_divergence_pow k B p.val
    (fun j => (E.contDiffAt_intrinsicDegreeOneCurrent hk hU hg hb p u j).differentiableAt
      (by simp))
  change ((∑ j, dirDeriv (coordDir n j) (C j.succ) p.val) - C 0 p.val) / p.val.1^(k-1) =
    (k : ℝ) * B 0 p.val + p.val.1 * ∑ j, dirDeriv (coordDir n j) (B j) p.val - S p.val
  simp only [he, (hC p 0).1, hderiv]
  apply (div_eq_iff (pow_ne_zero _ hr)).2
  apply mul_left_cancel₀ hr
  rw [mul_sub, hdiv, ← mul_assoc, hrpow, ← hrpow]
  ring

/-- The normalized degree-one label of a stationary slice satisfies the
degree-one block of Proposition 2.9 with the signed physical source. -/
theorem scaled_degreeOneOp_eq_source
    (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) :
    p.val.1 ^ 2 • degreeOneOp k (fun y => (P.gauge y).2) p.val =
      simonDegreeOneSource A hs D v hk (fun y => (P.gauge y).1)
        (fun y => (P.gauge y).2) P.height p.val := by
  have hz (u : linkDegreeOneSubspace A k) :
      simonPhysicalTestedBalance A D v hk (fun y => (P.gauge y).1)
        (fun y => (P.gauge y).2) P.height 0 u 0 p.val / p.val.1 ^ (k - 1) = 0 := by
    rw [E.physicalTestedDegreeOneBalance_eq_scaled_intrinsicDegreeOneBalance hk hU hg hb,
      E.scaled_intrinsicDegreeOneCurrent_eq_source hM hk hU hg hb, sub_self]
  simp only [simonDegreeOneSource, simonDegreeOneEuler, simonJacobiCurrentVector,
    hz, zero_smul, Finset.sum_const_zero, sub_zero]

end SimonPhysicalSlice.EmbeddedRegularSlice

end
end Schauder.Analyticity
