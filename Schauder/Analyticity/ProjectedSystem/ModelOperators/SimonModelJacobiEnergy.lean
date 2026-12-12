import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelNormalIndexEnergy
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelTranslationHessian

/-! # The three energies of the normal index form at the model cone -/

namespace Schauder.Analyticity
open Set MeasureTheory
open scoped InnerProductSpace
noncomputable section
variable {l d k n : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

/-- The manuscript's translation energy with the concrete positive Gram form G₀. -/
def simonModelTranslationEnergyDensity (k : ℕ) (a : Point n → Vec d) (p : Point n) : ℝ :=
  p.1^(k-1) * ∑ j, ⟪simonTranslationGramOperator A hs (dirDeriv (coordDir n j) a p),
    dirDeriv (coordDir n j) a p⟫_ℝ

/-- Base-gradient and angular Jacobi energies of the physical, undivided height. -/
def simonModelHighEnergyDensity (k : ℕ) (h : Point n → SmoothNormalSection A) (p : Point n) : ℝ :=
  p.1^(k-1) * ((∑ j, ‖dirDeriv (coordDir n j) (fun x => (smoothLinkSobolev A hs 0 (h x)).val) p‖^2) +
    (p.1^2)⁻¹ * ∫ θ, ⟪((simonNegativeLinkJacobi A hs (h p)).val θ).val,((h p).val θ).val⟫_ℝ ∂A.riemannianVolume)

theorem simonTranslationHighIndexDensity_eq (k : ℕ) (a : Point n → Vec d) (h : Point n → SmoothNormalSection A)
    (p : Point n) :
    simonTranslationHighIndexDensity A hs k a h p =
      simonModelTranslationEnergyDensity A hs k a p + simonModelHighEnergyDensity A hs k h p := by
  have he (u : Vec d) : ⟪simonTranslationGramOperator A hs u,u⟫_ℝ = ‖linkTranslationJetLinear A hs u‖^2 := by
    let L := (linkTranslationJetLinear A hs).toContinuousLinearMap
    change ⟪L.adjoint (L u),u⟫_ℝ = ‖L u‖^2
    rw [ContinuousLinearMap.adjoint_inner_left,real_inner_self_eq_norm_sq]
  simp only [simonTranslationHighIndexDensity,simonModelTranslationEnergyDensity,simonModelHighEnergyDensity,he,mul_add]
  ring

/-- Integrated normal Jacobi index of a simultaneous variation. The measures use
the induced link metric and the Euclidean positive-radius base cylinder. -/
theorem integral_simonConeNormalIndexDensity (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (h : Point n → SmoothNormalSection A)
    (hh : ∀ x, is_high_link_section A k (smoothLinkSobolev A hs 0 (h x)))
    (ha : Differentiable ℝ a) (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b)
    (hsupp : ∀ p ∈ tsupport b, 0 < p.1)
    (hd : Differentiable ℝ (fun x => (smoothLinkSobolev A hs 0 (h x)).val)) (Ω : Set (Vec n))
    (hi : IntegrableOn (simonConeNormalIndexDensity A hs a b h) (Ioi 0 ×ˢ Ω))
    (hat : IntegrableOn (simonModelTranslationEnergyDensity A hs k a) (Ioi 0 ×ˢ Ω))
    (hhi : IntegrableOn (simonModelHighEnergyDensity A hs k h) (Ioi 0 ×ˢ Ω)) :
    (∫ p in Ioi (0:ℝ) ×ˢ Ω, simonConeNormalIndexDensity A hs a b h p) =
      (∫ p in Ioi (0:ℝ) ×ˢ Ω, simonModelTranslationEnergyDensity A hs k a p) +
      (∫ p in Ioi (0:ℝ) ×ˢ Ω, p.1^(k+1) * ∑ j, ‖dirDeriv (coordDir n j) b p‖^2) +
      ∫ p in Ioi (0:ℝ) ×ˢ Ω, simonModelHighEnergyDensity A hs k h p := by
  have he := integral_simonConeNormalIndexDensity_sub A hs hmin hk a b h hh ha hb hc hsupp hd Ω
  simp_rw [simonTranslationHighIndexDensity_eq] at he
  rw [integral_sub (f := simonConeNormalIndexDensity A hs a b h) (g := fun p => simonModelTranslationEnergyDensity A hs k a p + simonModelHighEnergyDensity A hs k h p) hi (hat.add hhi),integral_add (f := simonModelTranslationEnergyDensity A hs k a) (g := simonModelHighEnergyDensity A hs k h) hat hhi] at he
  linarith

end
end Schauder.Analyticity
