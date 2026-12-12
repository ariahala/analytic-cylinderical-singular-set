import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelConeStationarity
import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneRadialEnergyCancellation

/-! # First variation of the stationary cone on a positive annulus -/

namespace Schauder.Analyticity

open MeasureTheory Set TauCeti.Manifold Bundle
open scoped InnerProductSpace ContDiff Manifold
noncomputable section
variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

/-- At each fixed axial parameter, the radial and angular first variations
cancel for a horizontal test field, component by component. This applies
also to the acceleration of a compactly supported nonlinear variation. -/
theorem modelCone_firstVariation_coordinate (hmin : is_minimal_spherical_link A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (a : Fin d) (X : ℝ → Γ → ℝ)
    (hX : ∀ θ, ContDiff ℝ 1 (fun r => X r θ))
    (hcompact : ∀ θ, HasCompactSupport (fun r => X r θ))
    (hpos : ∀ θ, tsupport (fun r => X r θ) ⊆ Ioi 0)
    (hangular : letI := A.chartedSpace; ∀ r, ContMDiff (𝓘(ℝ,Vec l)) 𝓘(ℝ) 1 (X r))
    (hd : ∀ r, Continuous (fun θ => deriv (fun s => X s θ) r))
    (hint : Integrable (fun z : ℝ × Γ => z.1^l * (deriv (fun s => X s z.2) z.1 * z.2.val a) +
      (z.1^(l-1) * (l:ℝ)) * (X z.1 z.2 * z.2.val a))
      ((volume.restrict (Ioi 0)).prod A.riemannianVolume)) :
    letI := A.chartedSpace
    letI := A.isManifold
    letI : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
    (∫ r in Ioi (0:ℝ), r^l * (∫ θ, deriv (fun s => X s θ) r * θ.val a ∂A.riemannianVolume) +
      r^(l-1) * ∫ θ, inner ℝ (mgradient (𝓘(ℝ,Vec l)) (X r) θ)
        (mgradient (𝓘(ℝ,Vec l)) (fun z : Γ => z.val a) θ) ∂A.riemannianVolume) = 0 := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ,Vec l)) (n := ∞)
    (F := Vec l) (V := fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ)
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ,Vec l)) Γ)
    infer_instance
  let Y (r : ℝ) (θ : Γ) := r^l * (deriv (fun s => X s θ) r * θ.val a) +
    (r^(l-1) * (l:ℝ)) * (X r θ * θ.val a)
  have hz : Continuous (fun θ : Γ => θ.val a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp continuous_subtype_val
  have hinner (r : ℝ) : (∫ θ, Y r θ ∂A.riemannianVolume) =
      r^l * (∫ θ, deriv (fun s => X s θ) r * θ.val a ∂A.riemannianVolume) +
      r^(l-1) * ∫ θ, inner ℝ (mgradient (𝓘(ℝ,Vec l)) (X r) θ)
        (mgradient (𝓘(ℝ,Vec l)) (fun z : Γ => z.val a) θ) ∂A.riemannianVolume := by
    rw [modelLink_integral_gradient_position A hmin hs a (X r) (hangular r)]
    have h₁ := ((hd r).mul hz).integrable_of_hasCompactSupport (μ := A.riemannianVolume) (HasCompactSupport.of_compactSpace _)
    have h₂ := ((hangular r).continuous.mul hz).integrable_of_hasCompactSupport (μ := A.riemannianVolume) (HasCompactSupport.of_compactSpace _)
    unfold Y
    have i₁ : Integrable (fun θ : Γ => r^l * (deriv (fun s => X s θ) r * θ.val a)) A.riemannianVolume := h₁.const_mul _
    have i₂ : Integrable (fun θ : Γ => (r^(l-1) * (l:ℝ)) * (X r θ * θ.val a)) A.riemannianVolume := h₂.const_mul _
    rw [integral_add i₁ i₂,integral_const_mul,integral_const_mul,mul_assoc]
  simp_rw [← hinner]
  rw [integral_integral_swap (f := Y) hint]
  have hzero (θ : Γ) : (∫ r in Ioi (0:ℝ), Y r θ) = 0 := by
    let G (r : ℝ) := (r^l * X r θ) * θ.val a
    have hg : ContDiff ℝ 1 G := ((contDiff_id.pow l).mul (hX θ)).mul contDiff_const
    have hc : HasCompactSupport G := (hcompact θ).mono fun r hr hx => hr (by simp [G,hx])
    have hdG (r : ℝ) : deriv G r = Y r θ := by
      have h := (((hasDerivAt_pow l r).mul ((hX θ).differentiable one_ne_zero r).hasDerivAt).mul_const (θ.val a)).deriv
      change deriv (fun r => r^l * X r θ * θ.val a) r = _
      rw [show deriv (fun r => r^l * X r θ * θ.val a) r = _ from h]
      dsimp [Y]
      ring
    simp_rw [← hdG]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
      have ho : r ∉ tsupport (fun s => X s θ) := fun h => hr (hpos θ h)
      rw [hdG]; simp [Y,deriv_of_notMem_tsupport ho,image_eq_zero_of_notMem_tsupport ho])]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hg hc (1:ℝ)
  simp only [hzero,integral_zero]

end
end Schauder.Analyticity
