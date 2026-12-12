import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Geometry.Link.Spectral.LinkExceptionalFiniteSpan

/-!
# The denominator of the complementary Jacobi inverse

The completed angular order-zero space has a smooth Jacobi spectrum. On
each eigenjet perpendicular to the degree-one eigenspace, the shifted
Jacobi coefficient can be inverted. Compactness gives a gap on both sides
of the degree-one eigenvalue, so the coefficient division gains one
spectral weight uniformly.
-/

namespace Schauder.Analyticity

open scoped InnerProductSpace

open private finite_of_orthonormal_subthreshold_eigenjets
  from Schauder.Geometry.Link.Spectral.LinkExceptionalFiniteSpan

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A nonzero Jacobi eigenjet is perpendicular to the degree-one eigenspace
exactly when its eigenvalue differs from the degree-one eigenvalue. -/
theorem mem_linkDegreeOneSubspace_orthogonal_iff_eigenvalue_ne (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) {μ : ℝ} {v : LinkJetL2 A 0}
    (hv : v ∈ linkEigenJets A μ) (hv_ne : v ≠ 0) :
    v ∈ (linkDegreeOneSubspace A k)ᗮ ↔ μ ≠ (k : ℝ) - 1 := by
  have hE := coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k
  rw [Submodule.mem_orthogonal]
  constructor
  · intro horth hμ
    have hvE : v ∈ linkDegreeOneSubspace A k := by
      change v ∈ (linkDegreeOneSubspace A k : Set (LinkJetL2 A 0))
      rw [hE, ← hμ]
      exact hv
    exact hv_ne (inner_self_eq_zero.mp (horth v hvE))
  · intro hμ w hw
    have hwE : w ∈ linkEigenJets A ((k : ℝ) - 1) := by
      rw [← hE]
      exact hw
    exact inner_eq_zero_of_mem_linkEigenJets A hsphere hμ.symm hwE hv

private theorem finite_linkEigenvalues_le_nat (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    {μ : ℝ | μ ≤ (k : ℝ) ∧ ∃ v : LinkJetL2 A 0, v ∈ linkEigenJets A μ ∧ v ≠ 0}.Finite := by
  let S : Set ℝ := {μ | μ ≤ (k : ℝ) ∧ ∃ v : LinkJetL2 A 0, v ∈ linkEigenJets A μ ∧ v ≠ 0}
  choose v hv hne using fun μ : S => μ.property.2
  let b (μ : S) : LinkJetL2 A 0 := (‖v μ‖⁻¹ : ℝ) • v μ
  have hb (μ : S) : b μ ∈ linkEigenJets A μ.val := by
    simpa only [b, zero_smul, add_zero] using
      linear_combination_mem_linkEigenJets A hsphere μ.val (v μ) 0 (hv μ)
        (zero_mem_linkEigenJets A hsphere μ.val) (‖v μ‖⁻¹) 0
  have hOrthonormal : Orthonormal ℝ b := by
    constructor
    · intro μ
      exact norm_smul_inv_norm (𝕜 := ℝ) (hne μ)
    · intro μ ν hμν
      exact inner_eq_zero_of_mem_linkEigenJets A hsphere
        (fun h => hμν (Subtype.ext h)) (hb μ) (hb ν)
  letI : Finite S := finite_of_orthonormal_subthreshold_eigenjets A hsphere
    (k := k + 1) b Subtype.val hOrthonormal fun μ => by
      refine ⟨?_, hb μ⟩
      simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using μ.property.1
  exact Set.toFinite S

/-- The shifted angular eigenvalue has a positive absolute lower bound on
the exact degree-one complement. This includes the eigenvalues on either
side of the degree-one eigenvalue. -/
theorem exists_linkDegreeOneComplement_shiftedJacobi_gap (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {μ : ℝ} {v : LinkJetL2 A 0}, v ∈ linkEigenJets A μ → v ≠ 0 →
        v ∈ (linkDegreeOneSubspace A k)ᗮ → δ ≤ |((k : ℝ) - 1) - μ| := by
  let τ : ℝ := (k : ℝ) - 1
  let S : Set ℝ := {μ | μ ≤ (k : ℝ) ∧ ∃ v : LinkJetL2 A 0, v ∈ linkEigenJets A μ ∧ v ≠ 0}
  let T : Set ℝ := {μ | μ ∈ S ∧ μ ≠ τ}
  have hS : S.Finite := finite_linkEigenvalues_le_nat A hsphere k
  have hT : T.Finite := hS.subset fun _ h => h.1
  have hτ : τ ∈ Tᶜ := fun h => h.2 rfl
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hT.isClosed.isOpen_compl τ hτ
  refine ⟨min ε 1, lt_min hε zero_lt_one, ?_⟩
  intro μ v hv hv_ne horth
  have hμ : μ ≠ τ :=
    (mem_linkDegreeOneSubspace_orthogonal_iff_eigenvalue_ne A hsphere k hv hv_ne).mp horth
  change min ε 1 ≤ |τ - μ|
  by_cases hm : μ ≤ (k : ℝ)
  · refine (min_le_left _ _).trans (le_of_not_gt fun hlt => ?_)
    have hmBall : μ ∈ Metric.ball τ ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm μ τ]
      exact hlt
    exact hball hmBall ⟨⟨hm, v, hv, hv_ne⟩, hμ⟩
  · have hlt : (k : ℝ) < μ := lt_of_not_ge hm
    have hτμ : τ - μ < 0 := by
      dsimp only [τ]
      linarith only [hlt]
    rw [abs_of_neg hτμ]
    refine (min_le_right _ _).trans ?_
    dsimp only [τ]
    linarith only [hlt]

/-- Dividing by the shifted Jacobi eigenvalue in the degree-one complement
inverts that coefficient and bounds the result with weight `1 + |μ|`. -/
theorem exists_linkDegreeOneComplement_inverseCoefficient_bound (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ : ℝ} {v : LinkJetL2 A 0}, v ∈ linkEigenJets A μ → v ≠ 0 →
        v ∈ (linkDegreeOneSubspace A k)ᗮ → ∀ f : ℝ,
          let shifted := ((k : ℝ) - 1) - μ
          shifted * (f / shifted) = f ∧ (1 + |μ|) * |f / shifted| ≤ C * |f| := by
  obtain ⟨δ, hδ, hgap⟩ := exists_linkDegreeOneComplement_shiftedJacobi_gap A hsphere k
  let τ : ℝ := (k : ℝ) - 1
  let R : ℝ := (1 + |τ|) / δ
  have hR : 0 ≤ R := div_nonneg (by positivity) hδ.le
  refine ⟨1 + R, by positivity, ?_⟩
  intro μ v hv hv_ne horth f shifted
  have hshifted : δ ≤ |shifted| := hgap hv hv_ne horth
  have hpos : 0 < |shifted| := hδ.trans_le hshifted
  have hne : shifted ≠ 0 := abs_pos.mp hpos
  have htriangle : |μ| ≤ |τ| + |shifted| := by
    have hsum : τ + -shifted = μ := by
      dsimp only [shifted, τ]
      ring
    simpa only [hsum, abs_neg] using abs_add_le τ (-shifted)
  have hRatio : 1 + |τ| ≤ R * |shifted| := by
    calc
      _ = R * δ := (div_mul_cancel₀ _ hδ.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hshifted hR
  have hweight : 1 + |μ| ≤ (1 + R) * |shifted| := by
    linarith only [htriangle, hRatio]
  constructor
  · exact mul_div_cancel₀ f hne
  · rw [abs_div, ← mul_div_assoc]
    apply (div_le_iff₀ hpos).2
    calc
      _ ≤ ((1 + R) * |shifted|) * |f| := mul_le_mul_of_nonneg_right hweight (abs_nonneg _)
      _ = _ := by ring

end Schauder.Analyticity
