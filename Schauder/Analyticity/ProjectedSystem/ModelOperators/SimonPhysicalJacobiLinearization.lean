import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiPointwise
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiHighRange
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiTranslationNormalization

/-! # Normalized translation and degree-one linearization -/

namespace Schauder.Analyticity
open Set Metric
open scoped InnerProductSpace
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- Reconstruct a finite-dimensional current from its components in the
standard orthonormal basis. -/
def simonJacobiCurrentVector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (C : E → ℝ) : E :=
  let e := stdOrthonormalBasis ℝ E
  ∑ i, C (e i) • e i

private theorem hasDerivAt_currentVector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : ℝ → E → ℝ} {X : E} {s : ℝ}
    (hF : ∀ a, HasDerivAt (fun t => F t a) ⟪X,a⟫_ℝ s) :
    HasDerivAt (fun t => simonJacobiCurrentVector (F t)) X s := by
  let e := stdOrthonormalBasis ℝ E
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hF (e i)).smul_const (e i)).congr_deriv
  simpa only [OrthonormalBasis.repr_apply_apply,real_inner_comm X] using e.sum_repr X

/-- The vector-valued translation and degree-one balances linearize to
the precise scaled operators from Proposition 2.9. The isolated vertex
makes the translation Gram form invertible. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_normalizedPhysicalLowBalances
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hcone : is_minimal_cone_link A)
    (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (p : Point n) (hp : p ∈ Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R) :
    letI := finiteDimensional_linkDegreeOneSubspace A hs k
    let B (s : ℝ) := simonPhysicalTestedBalance A D v hkl (s • u.translation) (s • u.label) (s • u.field)
    let G := simonTranslationGramEquiv A hs (by omega) hcone
    (HasDerivAt (fun s => G.symm (simonJacobiCurrentVector (fun w => B s w 0 0 p / p.1^(k-2))))
      (p.1 • translationOp k u.translation p) 0) ∧
    HasDerivAt (fun s => simonJacobiCurrentVector (fun β => B s 0 β 0 p / p.1^(k-1)))
      (p.1^2 • degreeOneOp k u.label p) 0 := by
  intro B G
  let _ : FiniteDimensional ℝ (linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  have ha (w : Vec d) (β : linkDegreeOneSubspace A k) := hg.hasDerivAt_scaledPhysicalBalances
    hU h₀ hv hcone.1 hk hkl R hK hKR D u w β (SimonCompactJacobiTest.zeroSection A)
    SimonCompactJacobiTest.zeroSection_high p hp
  refine ⟨hasDerivAt_simonTranslationGram_normalize A hs (by omega) hcone ?_,?_⟩
  · exact hasDerivAt_currentVector (fun w => (ha w 0).1)
  · exact hasDerivAt_currentVector (fun β => (ha 0 β).2.1)

/-- The scaled high operator is the unique geometric high L² representative
of the pointwise derivative against every smooth high direction. -/
theorem HasSimonGaugeModelGeometry.highPhysicalBalance_derivative_iff
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0=0)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k) (hkl : k=l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (p : Point n) (hp : p ∈ Ioo (0:ℝ) R ×ˢ ball (0 : Vec n) R)
    {X : LinkJetL2 A 0} (hX : X ∈ linkSobolevSubspace A 0 ⊓ (simonModelLowSpace A k)ᗮ) :
    let H := fun y => (smoothLinkSobolev A hs 0 (u.height y)).val
    let J := (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (u.height p))).val
    (∀ η : SmoothNormalSection A, is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
      HasDerivAt (fun s : ℝ => simonPhysicalTestedBalance A D v hkl (s • u.translation)
        (s • u.label) (s • u.field) 0 0 (simonJacobiFixedField A η) p / p.1^(k-2))
        ⟪X,(smoothLinkSobolev A hs 0 η).val⟫_ℝ 0) ↔
      X = p.1 • (translationOp k H p - (p.1^2)⁻¹ • J) := by
  intro H J
  have hvary (η : SmoothNormalSection A) (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η)) :=
    (hg.hasDerivAt_scaledPhysicalBalances hU h₀ hv hmin hk hkl R hK hKR D u 0 0 η hη p hp).2.2
  constructor
  · intro hx
    apply eq_of_simonHighPairings hX (Submodule.smul_mem _ _ (simonCompactJacobiTest_highOperator_mem hmin u p))
    exact fun η hη => (hx η hη).unique (hvary η hη)
  · rintro rfl
    exact hvary

end
end Schauder.Analyticity
