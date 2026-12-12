import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaTaylor

/-! # The area covector is unchanged by local agreement of link families -/

namespace Schauder.Analyticity

open Filter Set
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {v w : E → NormalSection Γ} {U : Set E}

set_option maxRecDepth 1000 in
set_option maxHeartbeats 600000 in
/-- The covariant area density depends only on the common link family on a
neighborhood of the label. This includes the label derivatives of the
spherical direction and of the polar normal transport. -/
theorem simonCovariantAreaFirstJetDensity_eq_of_family_eqOn (hU : IsOpen U) (hvw : EqOn v w U)
    (hk : k = l + 1) (i : Fin A.count) (x : Vec l) (j : SimonAreaFirstJet E n d l) (hj : j.1 ∈ U) :
    simonCovariantAreaFirstJetDensity A v hk i x j = simonCovariantAreaFirstJetDensity A w hk i x j := by
  have hVal := hvw hj
  have hNear : ∀ᶠ b in 𝓝 j.1, b ∈ U := hU.mem_nhds hj
  have hDir (θ : Γ) : (fun b => linkDirection (v b) θ) =ᶠ[𝓝 j.1] (fun b => linkDirection (w b) θ) :=
    hNear.mono fun b hb => congrArg (fun u => linkDirection u θ) (hvw hb)
  have hPolar (θ : Γ) : (fun b => linkPolarNormalTransportAt (v b) θ) =ᶠ[𝓝 j.1]
      (fun b => linkPolarNormalTransportAt (w b) θ) :=
    hNear.mono fun b hb => congrArg (fun u => linkPolarNormalTransportAt u θ) (hvw hb)
  have hBase (a : Vec d) (t : E) (q r : Vec d) (u : Point n) :
      simonSliceBaseTangent v (A.param i x) j.1 a t q r u =
      simonSliceBaseTangent w (A.param i x) j.1 a t q r u := by
    simp only [simonSliceBaseTangent, (hDir (A.param i x)).fderiv_eq (𝕜 := ℝ),
      (hPolar (A.param i x)).fderiv_eq (𝕜 := ℝ), hVal]
  have hAngular (q r : Vec d) (u : Vec l) :
      simonSliceAngularTangent (n := n) A v i x j.1 q r u =
        simonSliceAngularTangent (n := n) A w i x j.1 q r u := by
    simp only [simonSliceAngularTangent, hVal]
  have hFrame (z : Vec l →L[ℝ] Vec d) :
      simonSliceEuclideanJetFrame A v hk i x j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 z =
      simonSliceEuclideanJetFrame A w hk i x j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1 z := by
    funext a
    simp only [simonSliceEuclideanJetFrame, hBase, hAngular]
  simp only [simonCovariantAreaFirstJetDensity, simonCovariantHeightJetDensity, simonSliceEuclideanJetDensity, hFrame]

/-- Both the pointwise covector and its linearization agree for two link
families that agree on an open set of labels. -/
theorem simonCovariantAreaCovector_fderiv_eq_of_family_eqOn (hU : IsOpen U) (hvw : EqOn v w U)
    (hk : k = l + 1) (i : Fin A.count) (x : Vec l) (j : SimonAreaFirstJet E n d l) (hj : j.1 ∈ U) :
    let F := simonCovariantAreaFirstJetDensity (n := n) A v hk i x
    let G := simonCovariantAreaFirstJetDensity (n := n) A w hk i x
    fderiv ℝ F j = fderiv ℝ G j ∧ fderiv ℝ (fderiv ℝ F) j = fderiv ℝ (fderiv ℝ G) j := by
  intro F G
  have hOpen : IsOpen {a : SimonAreaFirstJet E n d l | a.1 ∈ U} := hU.preimage continuous_fst
  have hEq : EqOn F G {a : SimonAreaFirstJet E n d l | a.1 ∈ U} := fun a ha =>
    simonCovariantAreaFirstJetDensity_eq_of_family_eqOn hU hvw hk i x a ha
  have hCov : EqOn (fderiv ℝ F) (fderiv ℝ G) {a : SimonAreaFirstJet E n d l | a.1 ∈ U} := fun a ha =>
    (hEq.eventuallyEq_of_mem (hOpen.mem_nhds ha)).fderiv_eq
  exact ⟨hCov hj, (hCov.eventuallyEq_of_mem (hOpen.mem_nhds hj)).fderiv_eq⟩

end Schauder.Analyticity
