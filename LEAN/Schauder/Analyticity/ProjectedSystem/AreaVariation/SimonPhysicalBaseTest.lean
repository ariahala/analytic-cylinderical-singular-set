import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactFirstVariation

/-! # Compact base tests on precompact angular cells -/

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



set_option maxHeartbeats 1200000
set_option cleanup.letToHave false

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- A scalar test compactly supported in the base can multiply any smooth
physical velocity. One ambient test realizes the product at every angle. -/
theorem exists_ambientBaseTestVariation (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) {B : Set (Point n)} (hB : IsOpen B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (W : Point n → Γ → Vec (d+n))
    (hW : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => W z.1 (A.param i z.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    ∃ X : Vec (d+n) → Vec (d+n), ContDiff ℝ ∞ X ∧ HasCompactSupport X ∧
      (∀ i, EqOn (X ∘ P.euclideanLinkChart hk i)
        (simonEuclideanVelocity A hk i (fun p θ => φ p • W p θ)) (simonEuclideanChartSource A n τ hk i)) ∧
      regularSet (k+n) (weight M).support ∩ tsupport X ⊆ P.ambientPatch B := by
  let V (p : Point n) (θ : Γ) := φ p • W p θ
  let K := (Subtype.val ⁻¹' tsupport φ : Set (SimonAnnularCenter n τ)) ×ˢ (univ : Set Γ)
  have hcomp : IsCompact K := by
    apply IsCompact.prod _ isCompact_univ
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
      Set.inter_eq_right.mpr (hs.trans hsub)]
    exact hc
  have hVK : tsupport (fun z : SimonAnnularCenter n τ × Γ => V z.1.val z.2) ⊆ K := by
    apply closure_minimal _ hcomp.isClosed
    intro z hz
    refine ⟨subset_tsupport φ ?_,trivial⟩
    intro h
    exact hz (by simp [V,h])
  obtain ⟨X,hX,hcX,he,_,hloc⟩ := E.exists_globalAmbientVariation hk V
    (fun i => (hφ.comp contDiff_fst).contDiffOn.smul (hW i))
    (hcomp.of_isClosed_subset (isClosed_tsupport _) hVK)
    ((hB.preimage continuous_subtype_val).prod isOpen_univ)
    (fun z hz => ⟨hs (hVK hz).1,trivial⟩) isOpen_univ (subset_univ _)
  refine ⟨X,hX,hcX,?_,fun y hy => hloc ⟨hy.1.choose,hy.2⟩⟩
  intro i z hz
  let T := simonEuclideanChartCoords n hk
  exact he (⟨(T z).1,hz.1⟩,A.param i (T z).2)

/-- The stationarity pairing against a scalar base test times a physical
velocity, computed on the relatively compact chart refinement. -/
theorem precompactBaseTestVariations_sum_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : IsOpen B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (W : Point n → Γ → Vec (d+n))
    (hW : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : Point n × Vec l => W z.1 (A.param i z.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    ∑ j, ∫ x in simonPrecompactIntegrationCell D hk B j,
      fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk (D.index j)) x)
        (fderiv ℝ (simonEuclideanVelocity A hk (D.index j) (fun p θ => φ p • W p θ)) x) = 0 := by
  obtain ⟨X,hX,hcX,hm,hsX⟩ := E.exists_ambientBaseTestVariation hk hB hsub W hW φ hφ hc hs
  exact E.sum_precompactChartVariations_eq_zero hM hk p₀ hB.measurableSet hsub _ X (hX.of_le (by simp)) hcX hm hsX

/-- The compact-cover first-variation identity for a transverse translation. -/
theorem precompactTranslationVariations_sum_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : IsOpen B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (w : Vec d) (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    ∑ j, ∫ x in simonPrecompactIntegrationCell D hk B j,
      fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk (D.index j)) x)
        (fderiv ℝ (simonTranslationTest hk w φ) x) = 0 :=
  E.precompactBaseTestVariations_sum_eq_zero hM hk p₀ hB hsub
    (fun _ _ => (splitCoords d n).symm (w,0)) (fun _ => contDiffOn_const) φ hφ hc hs

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
