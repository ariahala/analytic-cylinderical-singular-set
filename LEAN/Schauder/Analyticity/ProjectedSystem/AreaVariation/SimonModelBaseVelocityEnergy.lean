import Schauder.Basic
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet
import Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy

/-! # Base-column projections and the Hilbert norm of the velocity derivative -/
namespace Schauder.Analyticity
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
open private continuousLinkCellL continuousLinkCellField memLp_continuousLinkCellField from Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet
open private cellWeight from Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection
open private zeroLinkJetIndexEquiv from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
open private sum_chartCellIntegral_eq_integral integrable_continuous_link from Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy
noncomputable section
variable {l d n : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) [CompactSpace Γ]

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Continuous ambient fields have exactly their intrinsic angular L² norm
in the chart-weighted realization. Normality and spatial smoothness are unnecessary. -/
theorem norm_sq_linkContinuousJetL (f : C(Γ,Vec d)) :
    ‖linkContinuousJetL A f‖^2 = ∫ θ, ‖f θ‖^2 ∂A.riemannianVolume := by
  let v := linkContinuousJetL A f
  let e := zeroLinkJetIndexEquiv A
  have hcell (i : Fin A.count) : ‖v (e.symm i)‖^2 =
      ∫ x in A.integrationCell i, Real.sqrt (linkChartMetric (A.param i) x).det *
        ‖f (A.param i x)‖^2 ∂(volume : Measure (Vec l)) := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    rw [← integral_indicator (A.measurableSet_integrationCell i)]
    apply integral_congr_ae
    filter_upwards [(memLp_continuousLinkCellField A i f).coeFn_toLp] with x hx
    change continuousLinkCellL A i f x = continuousLinkCellField A i f x at hx
    change ‖continuousLinkCellL A i f x‖^2 = _
    rw [hx]
    by_cases hi : x ∈ A.integrationCell i
    · simp [continuousLinkCellField,cellWeight,hi,norm_smul,mul_pow]
    · simp [continuousLinkCellField,cellWeight,hi]
  calc
    ‖v‖^2 = ∑ t, ‖v t‖^2 := PiLp.norm_sq_eq_of_L2 _ v
    _ = ∑ i, ‖v (e.symm i)‖^2 := Fintype.sum_equiv e _ _ fun t => by rw [e.symm_apply_apply]
    _ = _ := (Finset.sum_congr rfl (fun i _ => hcell i)).trans
      (sum_chartCellIntegral_eq_integral A (integrable_continuous_link A (f.continuous.norm.pow 2)))

/-- Polarization of the continuous-field L² realization. -/
theorem inner_linkContinuousJetL (f g : C(Γ,Vec d)) :
    ⟪linkContinuousJetL A f,linkContinuousJetL A g⟫_ℝ = ∫ θ, ⟪f θ,g θ⟫_ℝ ∂A.riemannianVolume := by
  have h := norm_sq_linkContinuousJetL A (f+g)
  rw [map_add,norm_add_sq_real,norm_sq_linkContinuousJetL,norm_sq_linkContinuousJetL] at h
  simp only [ContinuousMap.add_apply,norm_add_sq_real] at h
  have hf : Integrable (fun θ => ‖f θ‖^2) A.riemannianVolume := integrable_continuous_link A (f.continuous.norm.pow _)
  have hg : Integrable (fun θ => ‖g θ‖^2) A.riemannianVolume := integrable_continuous_link A (g.continuous.norm.pow _)
  have hm : Integrable (fun θ => 2 * ⟪f θ,g θ⟫_ℝ) A.riemannianVolume :=
    (integrable_continuous_link A (f.continuous.inner g.continuous)).const_mul 2
  have hs : Integrable (fun θ => ‖f θ‖^2 + 2*⟪f θ,g θ⟫_ℝ) A.riemannianVolume := hf.add hm
  rw [integral_add hs hg,integral_add hf hm,integral_const_mul] at h
  linarith

/-- Projecting the horizontal base speeds onto the model normals, squaring
and integrating gives the Hilbert norm of the differentiated full normal velocity.
The mode projection is fixed in the base variables. -/
theorem integral_projected_modelBaseSpeed (Y : Point n → Γ → Vec d) (N : Point n → C(Γ,Vec d))
    (hN : ∀ p θ, N p θ = (sphericalNormalFiber Γ θ).starProjection (Y p θ))
    (p v : Point n) (hY : ∀ θ, DifferentiableAt ℝ (fun x => Y x θ) p)
    (hd : DifferentiableAt ℝ N p) :
    (∫ θ, ‖(sphericalNormalFiber Γ θ).starProjection (dirDeriv v (fun x => Y x θ) p)‖^2 ∂A.riemannianVolume) =
      ‖dirDeriv v (fun x => linkContinuousJetL A (N x)) p‖^2 := by
  let f := dirDeriv v N p
  have he (θ : Γ) : f θ = (sphericalNormalFiber Γ θ).starProjection (dirDeriv v (fun x => Y x θ) p) := by
    let L := (sphericalNormalFiber Γ θ).starProjection
    let e := (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d)
    have eq : e ∘ N = L ∘ fun x => Y x θ := funext fun x => hN x θ
    have h1 := (e.hasFDerivAt.comp p hd.hasFDerivAt).fderiv
    have h2 := (L.hasFDerivAt.comp p (hY θ).hasFDerivAt).fderiv
    rw [eq,h2] at h1
    exact (congrArg (fun D : Point n →L[ℝ] Vec d => D v) h1).symm
  have hjet : dirDeriv v (fun x => linkContinuousJetL A (N x)) p = linkContinuousJetL A f :=
    congrArg (fun D : Point n →L[ℝ] LinkJetL2 A 0 => D v) (((linkContinuousJetL A).hasFDerivAt.comp p hd.hasFDerivAt).fderiv)
  rw [hjet,norm_sq_linkContinuousJetL]
  exact integral_congr_ae (Eventually.of_forall fun θ => congrArg (fun z : Vec d => ‖z‖^2) (he θ).symm)

end
end Schauder.Analyticity
