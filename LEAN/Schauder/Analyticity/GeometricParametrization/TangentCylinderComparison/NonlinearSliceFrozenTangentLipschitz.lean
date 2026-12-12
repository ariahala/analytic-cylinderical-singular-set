import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceFrozenTangentComparison
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NormalizedAngularSobolevRealization

/-! # Lipschitz dependence of the frozen normalized slice in angular Sobolev spaces -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- In any prescribed model neighborhoods, sufficiently small tilt and link
parameters determine normalized tangent slices. Their centers and labels
are Lipschitz in the two parameters, and their actual normal sections are
Lipschitz in every angular Sobolev space on one common parameter ball. -/
theorem SimonFixedTrialModelGeometry.exists_lipschitz_frozenTangentGauges
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {U : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0) {D : AnnularChartCover A}
    {parent : Fin D.count → Fin (annularChartCover A).count}
    (hidx : ∀ j, D.index j = (annularChartCover A).index (parent j))
    (hgeom : SimonFixedTrialModelGeometry (annularChartCover A) hsphere k n U v D parent)
    {Rmax ηmax : ℝ} (hRmax : 0 < Rmax) (hηmax : 0 < ηmax) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    let X := (Vec n →L[ℝ] Vec d) × B
    ∃ R η r : ℝ, 0 < R ∧ R ≤ Rmax ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < r ∧
      ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
      (∀ t ∈ closedBall (0 : X) r,
        ∃ (q : PhysicalAngularSlice Γ B) (χ : SmoothNormalSection A),
          q.IsSmallTangentGauge hsphere v t R η ∧ ∀ θ, (χ.val θ).val = q.normal θ) ∧
      ∀ t ∈ closedBall (0 : X) r, ∀ t' ∈ closedBall (0 : X) r,
        ∀ (q q' : PhysicalAngularSlice Γ B) (χ χ' : SmoothNormalSection A),
          q.IsSmallTangentGauge hsphere v t R η → q'.IsSmallTangentGauge hsphere v t' R η →
          (∀ θ, (χ.val θ).val = q.normal θ) → (∀ θ, (χ'.val θ).val = q'.normal θ) →
          ‖(q'.center,q'.label)-(q.center,q.label)‖ ≤ K₀ * ‖t'-t‖ ∧
            ∀ m, ‖smoothLinkSobolev A hsphere m χ' - smoothLinkSobolev A hsphere m χ‖ ≤ K m * ‖t'-t‖ := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let X := (Vec n →L[ℝ] Vec d) × B
  obtain ⟨R,η,r,hR,hRcap,hη,hηcap,hr,K₀,hK₀,J,hJ,hPair⟩ :=
    hgeom.exists_frozenTangentGaugePairComparison hsphere hk hl hcone hU h0 hv hidx hRmax hηmax
  obtain ⟨K,hK,hSob⟩ := D.exists_smoothLinkSobolev_sub_le_of_chart_derivative_bounds hsphere J hJ
  have hnormal (t : X) (q : PhysicalAngularSlice Γ B) (hq : q.IsSmallTangentGauge hsphere v t R η)
      (θ : Γ) : q.normal θ ∈ sphericalNormalFiber Γ θ :=
    (hq.normalized.1 θ).2.1
  have hsection (χ χ' : SmoothNormalSection A) (heq : ∀ θ, (χ.val θ).val = (χ'.val θ).val) :
      χ = χ' := Subtype.ext (funext fun θ => Subtype.ext (heq θ))
  have huniq (t : X) (ht : t ∈ closedBall (0 : X) r) (q q' : PhysicalAngularSlice Γ B)
      (hq : q.IsSmallTangentGauge hsphere v t R η) (hq' : q'.IsSmallTangentGauge hsphere v t R η) :
      (q.center,q.label) = (q'.center,q'.label) ∧ q.normal = q'.normal := by
    obtain ⟨_,_,_,_,hUnique,_,_⟩ := hPair t ht t ht
    exact ⟨(hUnique q hq).1.trans (hUnique q' hq').1.symm,(hUnique q hq).2.trans (hUnique q' hq').2.symm⟩
  refine ⟨R,η,r,hR,hRcap,hη,hηcap,hr,K₀,hK₀,K,hK,?_,?_⟩
  · intro t ht
    obtain ⟨q,_,hq,_,_,_,hJets⟩ := hPair t ht t ht
    obtain ⟨χ,hχ⟩ := D.exists_realizedSmoothNormalSection q.normal (hnormal t q hq)
      (fun j p hp => (hJets j p hp).1)
    exact ⟨q,χ,hq,congrFun hχ⟩
  · intro t ht t' ht' q q' χ χ' hq hq' hχ hχ'
    obtain ⟨p,p',hp,hp',_,hg,hJets⟩ := hPair t ht t' ht'
    obtain ⟨hg₀,hn₀⟩ := huniq t ht q p hq hp
    obtain ⟨hg₁,hn₁⟩ := huniq t' ht' q' p' hq' hp'
    obtain ⟨u,u',hu,hu',hbound⟩ := hSob p.normal p'.normal ‖t'-t‖ (norm_nonneg _)
      (fun θ => ⟨hnormal t p hp θ,hnormal t' p' hp' θ⟩)
      (fun j z hz => ⟨(hJets j z hz).1,(hJets j z hz).2.1⟩) (fun j z hz => (hJets j z hz).2.2)
    have heq := hsection χ u (fun θ => (hχ θ).trans ((congrArg (fun w : C(Γ,Vec d) => w θ) hn₀).trans
      (congrFun hu θ).symm))
    have heq' := hsection χ' u' (fun θ => (hχ' θ).trans ((congrArg (fun w : C(Γ,Vec d) => w θ) hn₁).trans
      (congrFun hu' θ).symm))
    exact ⟨hg₁ ▸ hg₀ ▸ hg,heq' ▸ heq ▸ hbound⟩

end Schauder.Analyticity
