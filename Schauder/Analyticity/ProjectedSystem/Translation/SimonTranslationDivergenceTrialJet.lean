import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceChart
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxInputs

/-! # The covariant flux input of a smooth normal trial -/
namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem fderiv_trialHeight (h : Point n → Vec d) {p : Point n} (hp : 0 < p.1)
    (hh : DifferentiableAt ℝ h p) (u : Point n) :
    fderiv ℝ h p u = p.1 • dirDeriv u (fun y => y.1⁻¹ • h y) p + u.1 • (p.1⁻¹ • h p) := by
  let Q (y : Point n) := y.1⁻¹ • h y
  let F := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  have hdQ : DifferentiableAt ℝ Q p := (F.differentiableAt.inv hp.ne').smul hh
  have he : h =ᶠ[𝓝 p] ((fun x : Point n => x.1) • Q) := by
    filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds
      (show p ∈ {y : Point n | 0 < y.1} from hp)] with y hy
    exact (smul_inv_smul₀ (ne_of_gt hy) _).symm
  exact congrArg (fun T : Point n →L[ℝ] Vec d => T u)
    (((F.hasFDerivAt.smul hdQ.hasFDerivAt).congr_of_eventuallyEq he).fderiv)

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 130000 in
/-- Recover exactly the six covariant slots of a trial from the sections
representing its divided height and the weighted derivatives of that height. -/
theorem simonTranslationCovariantTrialJet_eq_triple (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    {p : Point n} (hp : 0 < p.1) (χ : SmoothNormalSection A) (g : Fin (n+1) → SmoothNormalSection A)
    (hχ : ∀ θ : Γ, (χ.val θ).val = p.1⁻¹ • H p θ)
    (hg : ∀ j (θ : Γ), ((g j).val θ).val =
      p.1 • dirDeriv (coordDir n j) (fun y => y.1⁻¹ • H y θ) p)
    (hH : ∀ θ : Γ, DifferentiableAt ℝ (fun y => H y θ) p)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    simonTranslationCovariantTrialJet A a b H p i x =
      simonAngularFluxTripleJet (b p,fderiv ℝ a p,p.1 • fderiv ℝ b p) χ g i x := by
  let θ := A.param i x
  let pr := fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection
  let Q := fun y => (χ.val (A.param i y)).val
  have hD : fderiv ℝ Q x = p.1⁻¹ • fderiv ℝ (fun y => H p (A.param i y)) x := by
    have h : Q = p.1⁻¹ • (fun y => H p (A.param i y)) := funext (fun y => hχ _)
    rw [h, fderiv_const_smul_field]; rfl
  have hN : (fderiv ℝ pr x).flip (Q x) + (pr x).comp (fderiv ℝ Q x) = fderiv ℝ Q x := by
    have hpr := (A.contDiffAt_sphericalNormalProjection hs hx 1).differentiableAt (by decide)
    have hq := ((χ.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by decide)
    ext u : 1
    exact (fderiv_fixed_projection hpr hq
      (fun y => Submodule.starProjection_eq_self_iff.mpr (χ.val (A.param i y)).property) u).symm
  have hbase : fderiv ℝ (fun y => H y θ) p =
      ∑ j, (simonBaseCoordinate n j).smulRight (((g j).val θ).val + (coordDir n j).1 • (χ.val θ).val) := by
    apply ContinuousLinearMap.ext
    intro u
    conv_lhs => rw [← sum_simonBaseCoordinate_smul_coordDir u]
    simp only [map_sum,map_smul,sum_apply,ContinuousLinearMap.smulRight_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [hg,hχ,fderiv_trialHeight _ hp (hH θ)]
  let T := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A i x
  apply T.injective
  change T (T.symm _) = _
  rw [T.apply_symm_apply]
  change (b p, fderiv ℝ a p, p.1 • fderiv ℝ b p, p.1⁻¹ • H p θ,
    fderiv ℝ (fun y => H y θ) p, p.1⁻¹ • fderiv ℝ (fun y => H p (A.param i y)) x) =
    (_,_,_,Q x,_, (fderiv ℝ pr x).flip (Q x) + (pr x).comp (fderiv ℝ Q x))
  rw [hN,hD,hbase]
  rw [show Q x = p.1⁻¹ • H p θ from hχ θ]
  rfl

end
end Schauder.Analyticity
