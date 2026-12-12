import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonGlobalFirstVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonGlobalAmbientVariation
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTest

/-! # Testing the stationary physical slice by intrinsic source velocities -/

namespace Schauder.Analyticity

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}


/-- The chart representative of a physical velocity on the base times the link. -/
noncomputable def simonEuclideanVelocity (A : LinkAtlas l Γ) (hk : k = l+1)
    (i : Fin A.count) (V : Point n → Γ → Vec (d+n)) (x : Vec (k+n)) : Vec (d+n) :=
  let T := simonEuclideanChartCoords n hk
  V (T x).1 (A.param i (T x).2)

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- Every smooth velocity with compact support over the base test set has
integrable chart pairings whose sum vanishes over the entire link. -/
theorem physicalVariations_integrable_sum_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : IsOpen B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (V : Point n → Γ → Vec (d+n))
    (hV : ∀ i : Fin A.count, ContDiffOn ℝ ∞
      (fun w : Point n × Vec l => V w.1 (A.param i w.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (hc : HasCompactSupport (fun z : SimonAnnularCenter n τ × Γ => V z.1.val z.2))
    (hs : tsupport (fun z : SimonAnnularCenter n τ × Γ => V z.1.val z.2) ⊆
      ((Subtype.val ⁻¹' B) ×ˢ (univ : Set Γ))) :
    (∀ i, IntegrableOn (fun x => fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x)
      (fderiv ℝ (simonEuclideanVelocity A hk i V) x)) (simonChartIntegrationCell A hk B i)) ∧
    ∑ i, ∫ x in simonChartIntegrationCell A hk B i,
      fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x)
        (fderiv ℝ (simonEuclideanVelocity A hk i V) x) = 0 := by
  obtain ⟨X,hX,hcX,he,_,hXS⟩ := E.exists_globalAmbientVariation hk V hV hc
    ((hB.preimage continuous_subtype_val).prod isOpen_univ) hs isOpen_univ (subset_univ _)
  apply E.chartVariations_integrable_sum_eq_zero hM hk p₀ hB.measurableSet hsub _ X (hX.of_le (by simp)) hcX
  · intro i x hx
    let T := simonEuclideanChartCoords n hk
    exact he (⟨(T x).1,hx.1⟩,A.param i (T x).2)
  · exact fun y hy => hXS ⟨hy.1.choose,hy.2⟩

/-- Translation in a fixed transverse direction against a scalar base test is
an admissible physical variation at every angle. -/
theorem translationVariations_integrable_sum_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : IsOpen B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (w : Vec d) (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    (∀ i, IntegrableOn (fun x => fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x)
      (fderiv ℝ (simonTranslationTest hk w φ) x)) (simonChartIntegrationCell A hk B i)) ∧
    ∑ i, ∫ x in simonChartIntegrationCell A hk B i,
      fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x)
        (fderiv ℝ (simonTranslationTest hk w φ) x) = 0 := by
  let V (p : Point n) (_ : Γ) := φ p • (splitCoords d n).symm (w,0)
  let K := (Subtype.val ⁻¹' tsupport φ : Set (SimonAnnularCenter n τ)) ×ˢ (univ : Set Γ)
  have hcomp : IsCompact K := by
    apply IsCompact.prod _ isCompact_univ
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr (hs.trans hsub)]
    exact hc
  have hVK : tsupport (fun z : SimonAnnularCenter n τ × Γ => V z.1.val z.2) ⊆ K := by
    apply closure_minimal _ hcomp.isClosed
    intro z hz
    refine ⟨subset_tsupport φ ?_, trivial⟩
    intro h
    exact hz (by simp [V,h])
  exact E.physicalVariations_integrable_sum_eq_zero hM hk p₀ hB hsub V
    (fun _ => ((hφ.comp contDiff_fst).smul contDiff_const).contDiffOn)
    (hcomp.of_isClosed_subset (isClosed_tsupport _) hVK)
    (fun z hz => ⟨hs (hVK hz).1,trivial⟩)

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
