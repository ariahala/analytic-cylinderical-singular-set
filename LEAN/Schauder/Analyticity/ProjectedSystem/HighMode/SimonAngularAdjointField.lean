import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxGeometry
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelBaseVelocityEnergy
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelOrthogonalIndex

/-! # Normal fields represented by angular chart divergences -/

namespace Schauder.Analyticity

open Set Filter MeasureTheory Metric
open scoped Topology InnerProductSpace

open private integrable_continuous_link from Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Convert a Euclidean chart divergence density to a contribution to the
normal vector field measured in link volume. -/
def AnnularChartCover.angularDivergencePiece (D : AnnularChartCover A) (i : Fin D.count)
    (ρ : Γ → ℝ) (g : Vec l → Vec d) (θ : Γ) : Vec d :=
  let e := A.param (D.index i)
  let x := e.symm θ
  (ρ θ / Real.sqrt (linkChartMetric e x).det) • (sphericalNormalFiber Γ θ).starProjection (g x)

private theorem continuous_angularDivergencePiece (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin D.count)
    {ρ : Γ → ℝ} (hρ : Continuous ρ)
    (hsupp : tsupport ρ ⊆ A.param (D.index i) '' ball (D.center i) (D.radius i))
    {g : Vec l → Vec d} (hg : ContinuousOn g (A.param (D.index i)).source) :
    Continuous (D.angularDivergencePiece i ρ g) := by
  let e := A.param (D.index i)
  have hcore : ball (D.center i) (D.radius i) ⊆ e.source :=
    ball_subset_closedBall.trans (closedBall_subset_simonAngularSource D i)
  apply continuous_iff_continuousAt.mpr
  intro θ
  by_cases hθ : θ ∈ tsupport ρ
  · obtain ⟨x,hx,rfl⟩ := hsupp hθ
    have hx' := hcore hx
    have he : e x ∈ e.target := e.map_source hx'
    have heInv : ContinuousAt e.symm (e x) := e.symm.continuousAt he
    have hN := (A.contDiffAt_sphericalNormalProjection hsphere hx' 1).continuousAt
    have hd := (A.continuousOn_chartDensity (D.index i)).continuousAt (e.open_source.mem_nhds hx')
    have hlocal : ContinuousAt (fun y => (Real.sqrt (linkChartMetric e y).det)⁻¹ •
          (sphericalNormalFiber Γ (e y)).starProjection (g y)) x :=
      (hd.inv₀ (Real.sqrt_pos.mpr (A.posDef_chartMetric hx').det_pos).ne').smul
        (hN.clm_apply (hg.continuousAt (e.open_source.mem_nhds hx')))
    rw [← e.left_inv hx'] at hlocal
    apply (hρ.continuousAt.smul (hlocal.comp heInv)).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds he] with θ hθ
    change (ρ θ / _) • (sphericalNormalFiber Γ θ).starProjection (g (e.symm θ)) =
      ρ θ • ((Real.sqrt (linkChartMetric e (e.symm θ)).det)⁻¹ •
        (sphericalNormalFiber Γ (e (e.symm θ))).starProjection (g (e.symm θ)))
    rw [e.right_inv hθ, smul_smul, div_eq_mul_inv]
  · apply (continuousAt_const (y := (0 : Vec d))).congr_of_eventuallyEq
    have hO : IsClosed (tsupport ρ) := isClosed_closure
    filter_upwards [hO.isOpen_compl.mem_nhds hθ] with θ ht
    simp [AnnularChartCover.angularDivergencePiece, image_eq_zero_of_notMem_tsupport ht]

/-- A continuous chart divergence with a subordinate cutoff represents the
normal pairing on the link. The formula displays the density correction on each patch. -/
theorem AnnularChartCover.exists_normalDivergenceField (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (ρ : Fin D.count → Γ → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hsupp : ∀ i, tsupport (ρ i) ⊆ A.param (D.index i) '' ball (D.center i) (D.radius i))
    (g : Fin D.count → Vec l → Vec d) (hg : ∀ i, ContinuousOn (g i) (A.param (D.index i)).source) :
    ∃ V : C(Γ,Vec d), (∀ θ, V θ = ∑ i, D.angularDivergencePiece i (ρ i) (g i) θ) ∧
      (∀ θ, V θ ∈ sphericalNormalFiber Γ θ) ∧
      ∀ u : SmoothNormalSection A, (∫ θ, ⟪V θ,(u.val θ).val⟫_ℝ ∂A.riemannianVolume) =
        ∑ i, ∫ x in ball (D.center i) (D.radius i),
          ρ i (A.param (D.index i) x) *
            ⟪g i x,(u.val (A.param (D.index i) x)).val⟫_ℝ := by
  let V (i : Fin D.count) := D.angularDivergencePiece i (ρ i) (g i)
  have hV i : Continuous (V i) := continuous_angularDivergencePiece D hsphere i (hρ i) (hsupp i) (hg i)
  refine ⟨⟨fun θ => ∑ i, V i θ, continuous_finsetSum _ fun i _ => hV i⟩,fun _ => rfl,?_,?_⟩
  · intro θ
    change ∑ i, V i θ ∈ sphericalNormalFiber Γ θ
    apply Submodule.sum_mem
    intro i _
    exact (sphericalNormalFiber Γ θ).smul_mem _ ((sphericalNormalFiber Γ θ).starProjection_apply_mem _)
  · intro u
    have hu : Continuous (fun θ => (u.val θ).val) := by
      let _ := A.chartedSpace
      exact (SmoothNormalSection.contMDiff_ambient A u).continuous
    change (∫ θ, ⟪∑ i, V i θ,(u.val θ).val⟫_ℝ ∂A.riemannianVolume) = _
    simp only [sum_inner]
    rw [integral_finsetSum _ (fun i _ => integrable_continuous_link A ((hV i).inner hu))]
    refine Finset.sum_congr rfl fun i _ => ?_
    let e := A.param (D.index i)
    let B := ball (D.center i) (D.radius i)
    have hcore : B ⊆ e.source := ball_subset_closedBall.trans (closedBall_subset_simonAngularSource D i)
    let f (θ : Γ) := ⟪V i θ,(u.val θ).val⟫_ℝ
    have hz (θ : Γ) (hθ : θ ∉ e '' B) : f θ = 0 := by
      have h : ρ i θ = 0 := image_eq_zero_of_notMem_tsupport (fun ht => hθ (hsupp i ht))
      simp [f,V,AnnularChartCover.angularDivergencePiece,h]
    calc
      _ = ∫ θ in e '' B, f θ ∂A.riemannianVolume := (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
      _ = _ := by
        rw [A.setIntegral_riemannianVolume_param_image measurableSet_ball hcore]
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        have hm := (Real.sqrt_pos.mpr (A.posDef_chartMetric (hcore hx)).det_pos).ne'
        have hN : (sphericalNormalFiber Γ (e x)).starProjection (u.val (e x)).val = (u.val (e x)).val :=
          Submodule.starProjection_eq_self_iff.mpr (u.val (e x)).property
        change _ * ⟪(ρ i (e x) / Real.sqrt (linkChartMetric e (e.symm (e x))).det) •
          (sphericalNormalFiber Γ (e x)).starProjection (g i (e.symm (e x))),(u.val (e x)).val⟫_ℝ = _
        rw [e.left_inv (hcore hx),real_inner_smul_left,Submodule.inner_starProjection_left_eq_right,hN]
        dsimp only [e] at *
        field_simp [hm]

/-- Pairing with a complementary height test implements the high-mode
projection on a continuous angular source. -/
theorem inner_linkHighProjection_normalField [CompactSpace Γ] (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (V : C(Γ,Vec d)) (u : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hsphere 0 u)) :
    ⟪linkHighProjection A k (linkContinuousJetL A V),(smoothLinkSobolev A hsphere 0 u).val⟫_ℝ =
      ∫ θ, ⟪V θ,(u.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  let h := (smoothLinkSobolev A hsphere 0 u).val
  let S := simonModelLowSpace A k
  let _ : CompleteSpace S := (show IsClosed (S : Set (LinkJetL2 A 0)) from isClosed_closure).completeSpace_coe
  have hh : linkHighProjection A k h = h := by
    change linkHighProjection A k (lowerLinkJet A _ (smoothLinkSobolev A hsphere 0 u)) = _ at hu
    simpa only [lowerLinkJet_smoothLinkSobolev] using hu
  have ho := (S.mem_orthogonal' h).mp ((simonModel_high_iff_orthogonal A h).mp hh)
  let z := linkContinuousJetL A V
  have hzero := ho _ (S.orthogonalProjectionOnto z).property
  let w : C(Γ,Vec d) := ⟨fun θ => (u.val θ).val, by
    let _ := A.chartedSpace
    exact (SmoothNormalSection.contMDiff_ambient A u).continuous⟩
  change ⟪z - (S.orthogonalProjectionOnto z).val,h⟫_ℝ = _
  have hzero' : ⟪(S.orthogonalProjectionOnto z).val,h⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact hzero
  rw [inner_sub_left,hzero',sub_zero]
  rw [show h = linkContinuousJetL A w from (linkContinuousJetL_eq_smoothLinkSobolev A hsphere u w (fun _ => rfl)).symm]
  exact inner_linkContinuousJetL A V w

end
end Schauder.Analyticity
