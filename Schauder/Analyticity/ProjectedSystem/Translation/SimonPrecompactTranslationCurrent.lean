import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularIntegral
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationCurrent

/-! # Smooth translation currents in the precompact angular partition -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The weighted translation current computed on a partition by precompact
angular cells. Its density is the differential of the true chart Jacobian. -/
noncomputable def precompactWeightedTranslationCurrent (D : AnnularChartCover A)
    (hk : k = l+1) (w : Vec d) (j : Fin (n+1)) (p : Point n) : ℝ :=
  ∑ i, ∫ a in simonPrecompactAngularCell D i, P.translationCellFlux hk w (D.index i) j (p,a)

variable {P}

/-- Full rank of the reconstructed chart makes its translation flux smooth. -/
theorem EmbeddedRegularSlice.contDiffOn_translationCellFlux (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (w : Vec d) (i : Fin A.count) (j : Fin (n+1)) :
    ContDiffOn ℝ ∞ (P.translationCellFlux hk w i j)
      ((Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source) := by
  let T := simonEuclideanChartCoords n hk
  let F := P.euclideanLinkChart hk i
  intro z hz
  have hmem : T.symm z ∈ simonEuclideanChartSource A n τ hk i := by
    change T (T.symm z) ∈ (Ioo 0 (τ/16) ×ˢ ball 0 τ) ×ˢ (A.param i).source
    rwa [T.apply_symm_apply]
  obtain ⟨hf,hi⟩ := P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) hmem
  have hJ : ContDiffAt ℝ ∞ regularChartJacobian (fderiv ℝ F (T.symm z)) :=
    (analyticAt_regularChartJacobian hi).contDiffAt
  exact ((((hJ.fderiv_right (m := ∞) (by simp)).comp _ (hf.fderiv_right (m := ∞) (by simp))).comp
    z T.symm.contDiff.contDiffAt).clm_apply contDiffAt_const).contDiffWithinAt

/-- The chart fluxes integrated over the precompact partition give a smooth
function of the physical radius and spine coordinates. -/
theorem EmbeddedRegularSlice.contDiffOn_precompactWeightedTranslationCurrent
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1) (w : Vec d) (j : Fin (n+1)) :
    ContDiffOn ℝ ∞ (P.precompactWeightedTranslationCurrent D hk w j)
      (Ioo 0 (τ/16) ×ˢ ball 0 τ) :=
  ContDiffOn.sum fun i _ => contDiffOn_integral_simonPrecompactAngularCell D i
    (isOpen_Ioo.prod isOpen_ball) (E.contDiffOn_translationCellFlux hk w (D.index i) j)

/-- On any relatively compact physical base, the angularly integrated weak test
equals the first variation summed over the precompact partition. -/
theorem EmbeddedRegularSlice.sum_integral_precompactTranslationTestDensity_eq
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1) (w : Vec d)
    {B K : Set (Point n)} (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hsub : K ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) :
    (∑ i, ∫ z in simonPrecompactIntegrationCell D hk B i, P.translationTestDensity hk w φ (D.index i) z) =
      ∫ p in B, ∑ j, dirDeriv (coordDir n j) φ p * P.precompactWeightedTranslationCurrent D hk w j p := by
  apply P.sum_integral_translationTestDensity_eq_of_cells D.index (simonPrecompactAngularCell D)
    (measurableSet_simonPrecompactAngularCell D) hk w hB φ (hφ.differentiable (by simp))
  intro i j
  apply integrableOn_simonPrecompactAngularCell D i hBK hK
  have htest : Continuous (dirDeriv (coordDir n j) φ) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (htest.comp continuous_fst).continuousOn.mul
    ((E.contDiffOn_translationCellFlux hk w (D.index i) j).continuousOn.mono (Set.prod_mono hsub Subset.rfl))

end SimonPhysicalSlice
end Schauder.Analyticity
