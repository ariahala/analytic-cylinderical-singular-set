import Schauder.Analyticity.Foundations.StandingHypotheses.LinkModel
import Schauder.Estimates.FixedDomain.Minimal.LinkDegreeOneFinite

/-!
# Smooth realization of the degree-one parameter space

The order-zero Hilbert space used for the projection has the same degree-one
eigenspace as the smooth Jacobi equation. In particular, directional
integrability gives an integrating curve in every parameter direction.
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Every element of the closed degree-one subspace is the jet of a smooth
Jacobi field. The algebraic eigenspace is already closed by finite
dimensionality. -/
theorem coe_linkDegreeOneSubspace_eq_linkEigenJets (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    (linkDegreeOneSubspace A k : Set (LinkJetL2 A 0)) = linkEigenJets A ((k : ℝ) - 1) := by
  let μ := (k : ℝ) - 1
  let E : Submodule ℝ (LinkJetL2 A 0) :=
    { carrier := linkEigenJets A μ
      zero_mem' := zero_mem_linkEigenJets A hsphere μ
      add_mem' := fun {v w} hv hw => by
        simpa only [one_smul] using
          linear_combination_mem_linkEigenJets A hsphere μ v w hv hw 1 1
      smul_mem' := fun a v hv => by
        simpa only [zero_smul, add_zero] using
          linear_combination_mem_linkEigenJets A hsphere μ v 0 hv
            (zero_mem_linkEigenJets A hsphere μ) a 0 }
  have hspan : Submodule.span ℝ (linkEigenJets A μ) = E := E.span_eq
  have hclosure : linkDegreeOneSubspace A k = E.topologicalClosure := by
    change (Submodule.span ℝ (linkEigenJets A μ)).topologicalClosure = E.topologicalClosure
    rw [hspan]
  let _ : FiniteDimensional ℝ (linkDegreeOneSubspace A k) :=
    finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : FiniteDimensional ℝ E := Submodule.finiteDimensional_of_le
    (S₂ := linkDegreeOneSubspace A k) (by rw [hclosure]; exact Submodule.le_topologicalClosure E)
  rw [hclosure, E.isClosed_of_finiteDimensional.submodule_topologicalClosure_eq]
  rfl

/-- The degree-one link subspace is closed in the ambient Hilbert space. -/
instance : CompleteSpace ↥(linkDegreeOneSubspace A k) := by
  have hclosed : IsClosed (linkDegreeOneSubspace A k : Set (LinkJetL2 A 0)) := isClosed_closure
  exact hclosed.completeSpace_coe

/-- The chart's normalization is the orthogonal projection of the order-zero
Sobolev jet of its height. -/
theorem normalizedLinkParameter_iff_projection
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A)
    (b : ↥(linkDegreeOneSubspace A k)) :
    normalizedLinkParameter A k v b ↔
      (linkDegreeOneSubspace A k).orthogonalProjectionOnto (smoothLinkSobolev A hsphere 0 v).val
        = b := by
  constructor
  · rintro ⟨w, hw, horth⟩
    rw [smoothLinkSobolev_eq_of_ae A hsphere v hw]
    exact Subtype.ext ((linkDegreeOneSubspace A k).eq_starProjection_of_mem_orthogonal
      b.property horth)
  · intro hb
    refine ⟨(smoothLinkSobolev A hsphere 0 v).val, ae_smoothLinkSobolev A hsphere v, ?_⟩
    rw [← hb]
    exact (linkDegreeOneSubspace A k).sub_starProjection_mem_orthogonal _

/-- A degree-one Jacobi direction can be represented by a smooth eigenfield
with the prescribed normalized parameter. -/
theorem exists_normalizedLinkEigenfield (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (b : ↥(linkDegreeOneSubspace A k)) :
    ∃ φ : SmoothNormalSection A, satisfies_link_eigen_equation A ((k : ℝ) - 1) φ ∧
      normalizedLinkParameter A k φ b := by
  have hb : b.val ∈ linkEigenJets A ((k : ℝ) - 1) :=
    coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k ▸ b.property
  obtain ⟨φ, hφ, hjet⟩ := hb
  exact ⟨φ, hφ, b.val, hjet, by simp⟩

/-- The zero height has zero normalized parameter. -/
theorem normalizedLinkParameter_zero_of_height_zero (v : SmoothNormalSection A)
    (hv : v.val = 0) : normalizedLinkParameter A k v 0 := by
  refine ⟨0, ?_, by simp⟩
  rintro ⟨j, i, a⟩
  have hj : j = 0 := Fin.eq_zero j
  subst j
  rw [PiLp.zero_apply]
  have hzero :
      (⇑(0 : Lp (Vec d) 2 (volume : Measure (Vec l)))) =ᵐ[volume] 0 :=
    Lp.coeFn_zero (Vec d) 2 volume
  filter_upwards [hzero] with p hp
  rw [hp]
  simp [weightedJetComponent, hv, linkFrameJet, linkChartJet]

/-- The normalized parameters of integrating curves realize all degree-one
directions. The derivative here is the velocity in the parameter space
itself, as required in the obstruction argument. -/
theorem DegreeOneIntegrable.exists_normalized_curve
    (hint : DegreeOneIntegrable A k) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (ζ : ↥(linkDegreeOneSubspace A k)) :
    ∃ (w : ℝ → SmoothNormalSection A) (b : ℝ → ↥(linkDegreeOneSubspace A k)),
      (w 0).val = 0 ∧
      b 0 = 0 ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, isMinimalLinkGraph A (w t)) ∧
      tendsToZeroC2 A w (𝓝 0) ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, normalizedLinkParameter A k (w t) (b t)) ∧
      HasDerivAt b ζ 0 := by
  obtain ⟨φ, hφ, hparam⟩ := exists_normalizedLinkEigenfield hsphere ζ
  obtain ⟨w, hw₀, hmin, hlim, _, b, ξ, hξ, hb, hvel⟩ := hint φ hφ
  have hξζ : ξ = ζ :=
    ((normalizedLinkParameter_iff_projection hsphere φ ξ).1 hξ).symm.trans
      ((normalizedLinkParameter_iff_projection hsphere φ ζ).1 hparam)
  have hb₀ : b 0 = 0 :=
    ((normalizedLinkParameter_iff_projection hsphere (w 0) (b 0)).1
      (hb 0 (by constructor <;> norm_num))).symm.trans
        ((normalizedLinkParameter_iff_projection hsphere (w 0) 0).1
          (normalizedLinkParameter_zero_of_height_zero (k := k) (w 0) hw₀))
  exact ⟨w, b, hw₀, hb₀, hmin, hlim, hb, hξζ ▸ hvel⟩

end Schauder.Analyticity
