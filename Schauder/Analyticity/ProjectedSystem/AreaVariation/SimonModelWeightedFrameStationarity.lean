import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelLinkFrameStationarity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelBaseVelocityEnergy
import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneRadialEnergyCancellation

/-! # Integrated acceleration of a nonlinear model frame -/

namespace Schauder.Analyticity
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff Manifold
noncomputable section
variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) [CompactSpace Γ]

/-- The two actual first-variation contractions of a horizontal frame
acceleration cancel after integrating over the link and positive radius. -/
theorem modelCone_integral_frame_acceleration (hmin : is_minimal_spherical_link A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (X : ℝ → C(Γ,Vec d))
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) (hp : tsupport X ⊆ Ioi 0)
    (ha : letI := A.chartedSpace; ∀ r, ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 (X r)) :
    (∫ r in Ioi (0:ℝ), r^l * (∫ θ : Γ, ⟪θ.val,deriv (fun s => X s θ) r⟫_ℝ ∂A.riemannianVolume) +
      r^(l-1) * (∑ i : Fin A.count, ∫ x in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) x).det * modelLinkFrameAccelerationTrace A (X r) i x
        ∂(volume : Measure (Vec l)))) = 0 := by
  let z : C(Γ,Vec d) := ⟨Subtype.val,continuous_subtype_val⟩
  let L := (innerSL ℝ (linkContinuousJetL A z)).comp (linkContinuousJetL A)
  have hL (f : C(Γ,Vec d)) : L f = ∫ θ : Γ, ⟪θ.val,f θ⟫_ℝ ∂A.riemannianVolume :=
    inner_linkContinuousJetL A z f
  let G (r : ℝ) := r^l * L (X r)
  have hG : ContDiff ℝ 1 G := (contDiff_id.pow _).mul (L.contDiff.comp hX)
  have hcomp : HasCompactSupport G := hc.mono fun r hr hx => hr (by simp [G,hx])
  have hder (r : ℝ) : deriv G r = r^l * (∫ θ : Γ, ⟪θ.val,deriv (fun s => X s θ) r⟫_ℝ ∂A.riemannianVolume) +
      r^(l-1) * ((l:ℝ) * ∫ θ : Γ, ⟪θ.val,X r θ⟫_ℝ ∂A.riemannianVolume) := by
    have hd := (hX.differentiable one_ne_zero r).hasDerivAt
    have hl := ((hasDerivAt_pow l r).mul (L.hasFDerivAt.comp_hasDerivAt r hd)).deriv
    have he (θ : Γ) : deriv (fun s => X s θ) r = deriv X r θ :=
      ((ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).hasFDerivAt.comp_hasDerivAt r hd).deriv
    change deriv (fun r => r^l * L (X r)) r = _
    rw [show deriv (fun r => r^l * L (X r)) r = _ from hl]
    simp_rw [he,← hL]
    simp only [Function.comp_apply]
    ring
  simp_rw [modelLink_integral_frame_acceleration A hmin hs _ (ha _),← hder]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun r hr => by
    have ho : r ∉ tsupport X := fun h => hr (hp h)
    have he : G =ᶠ[nhds r] fun _ => 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp ho).mono fun x hx => by simp [G,hx]
    simpa only [deriv_const] using he.deriv_eq)]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport hG hcomp (1:ℝ)

end
end Schauder.Analyticity
