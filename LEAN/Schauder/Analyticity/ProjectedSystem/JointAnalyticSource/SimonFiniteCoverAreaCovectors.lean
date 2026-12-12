import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCovariantAreaSobolev
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonInnerChartAreaCutoffs
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonNormalizedFamilyChartFields

/-! # Exact angular Sobolev covectors on a common chart cover -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1500000 in
/-- One compactly covered link has exact Sobolev chart covectors with common
bounds whenever its direction and polar fields have the indicated analytic lifts. -/
theorem exists_sobolevAreaCovectors_on_finite_cover
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hα : α ≤ 1) (m n : ℕ) (hs : finrank ℝ (Vec l) < 2 * (m : ℝ))
    {U : Set E} (hU : IsOpen U) (hU₀ : (0 : E) ∈ U) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (hFields : ∀ (j : Fin C.count) (Ω : Opens (Vec l)),
      (Ω : Set (Vec l)) ⊆ C.curvatureChartCore j → Convex ℝ (Ω : Set (Vec l)) →
      ∃ (X : E → CkHolderSpaceOn (m+1) α Ω (Vec d))
        (P : E → CkHolderSpaceOn (m+1) α Ω (Vec d →L[ℝ] Vec d)),
        AnalyticOnNhd ℝ X U ∧ AnalyticOnNhd ℝ P U ∧
        (∀ b ∈ U, ∀ x : Ω, X b x = linkDirection (v b) (A.param (C.index j) x)) ∧
        ∀ b ∈ U, ∀ x : Ω, P b x = linkPolarNormalTransportAt (v b) (A.param (C.index j) x)) :
    let J := SimonAreaFirstJet E n d l
    ∃ (D : AnnularChartCover A) (t B L : ℝ) (F : Fin D.count → J → H^{(m : ℝ)}(Vec l)),
      0 < t ∧ 0 < B ∧ 0 < L ∧ ∀ i : Fin D.count,
        let S := ball (D.center i) (D.radius i)
        let density (x : Vec l) (j : J) := simonCovariantAreaFirstJetDensity A v hk (D.index i) x j
        F i 0 = 0 ∧ AnalyticOnNhd ℝ (F i) (ball 0 t) ∧ AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 t) ∧
        (∀ j ∈ ball 0 t, ∀ a : ℕ, ‖iteratedFDeriv ℝ a (fderiv ℝ (F i)) j‖ ≤ (a.factorial : ℝ) * (B * L ^ a)) ∧
        (∀ j ∈ ball 0 t, ∀ᵐ x ∂(volume : Measure (Vec l)).restrict S,
          inclusionLp (Nat.cast_nonneg m) (F i j) x = ((density x j - 1 : ℝ) : ℂ)) ∧
        ∀ j ∈ ball 0 t, ∀ x ∈ S, ∀ w : J,
          (chartBesselPointEvalL hs (Nat.cast_nonneg m) x (fderiv ℝ (F i) j w)).re = fderiv ℝ (density x) j w := by
  intro J
  obtain ⟨D,parent,Ω,χ,hIndex,hCharts⟩ := C.exists_innerAreaCutoffs
  let S (i : Fin D.count) := ball (D.center i) (D.radius i)
  let density (i : Fin D.count) (x : Vec l) (j : J) := simonCovariantAreaFirstJetDensity A v hk (D.index i) x j
  have hLocal (i : Fin D.count) : ∃ (r B L : ℝ) (F : J → H^{(m : ℝ)}(Vec l)),
      0 < r ∧ 0 < B ∧ 0 < L ∧ F 0 = 0 ∧ AnalyticOnNhd ℝ F (ball 0 r) ∧
      AnalyticOnNhd ℝ (fderiv ℝ F) (ball 0 r) ∧
      (∀ j ∈ ball 0 r, ∀ a : ℕ, ‖iteratedFDeriv ℝ a (fderiv ℝ F) j‖ ≤ (a.factorial : ℝ) * (B * L ^ a)) ∧
      (∀ j ∈ ball 0 r, ∀ᵐ x ∂(volume : Measure (Vec l)).restrict (S i),
        inclusionLp (Nat.cast_nonneg m) (F j) x = ((density i x j - 1 : ℝ) : ℂ)) ∧
      ∀ j ∈ ball 0 r, ∀ x ∈ S i, ∀ w : J,
        (chartBesselPointEvalL hs (Nat.cast_nonneg m) x (fderiv ℝ F j w)).re = fderiv ℝ (density i x) j w := by
    obtain ⟨_,hClose,hConv,hInner,hSmooth,_,hCompact,hSupp,hOne⟩ := hCharts i
    let j := parent i
    have hΩ : (Ω i : Set (Vec l)) ⊆ C.curvatureChartCore j := subset_closure.trans hClose
    obtain ⟨X,P,hX,hP,hXrep,hPrep⟩ := hFields j (Ω i) hΩ hConv
    have hSΩ : S i ⊆ Ω i := ball_subset_closedBall.trans hInner
    have hKS : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
      (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
    have h := exists_analytic_simonCovariantAreaSobolev (n := n) hsphere hk (C.index j) hConv hα hs
      (isCompact_closedBall _ _) (convex_closedBall _ _) hKS hΩ isOpen_ball hSΩ
      (hSmooth.of_le (by simp)) hCompact hSupp (fun x hx => hOne (ball_subset_closedBall hx))
      hU hU₀ v hv₀ X P hX hP hXrep hPrep
    simpa only [density, hIndex i, j] using h
  choose r B L F hr hB hL hZero hF hCov hFact hRep hEval using hLocal
  have hCommon : ∀ᶠ j : J in 𝓝 0, ∀ i : Fin D.count, j ∈ ball 0 (r i) :=
    eventually_all.2 (fun i => ball_mem_nhds (0 : J) (hr i))
  obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp hCommon
  let B₀ := 1 + ∑ i, B i
  let L₀ := 1 + ∑ i, L i
  have hBsum : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => (hB i).le
  have hLsum : 0 ≤ ∑ i, L i := Finset.sum_nonneg fun i _ => (hL i).le
  have hBmajor (i : Fin D.count) : B i ≤ B₀ :=
    (Finset.single_le_sum (fun i _ => (hB i).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hLmajor (i : Fin D.count) : L i ≤ L₀ :=
    (Finset.single_le_sum (fun i _ => (hL i).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨D,t,B₀,L₀,F,ht,add_pos_of_pos_of_nonneg zero_lt_one hBsum,
    add_pos_of_pos_of_nonneg zero_lt_one hLsum,?_⟩
  intro i
  have hsub' : ball (0 : J) t ⊆ ball 0 (r i) := fun j hj => hsub hj i
  refine ⟨hZero i,(hF i).mono hsub',(hCov i).mono hsub',?_,
    fun j hj => hRep i j (hsub' hj),fun j hj => hEval i j (hsub' hj)⟩
  intro j hj a
  refine (hFact i j (hsub' hj) a).trans ?_
  have hPow := pow_le_pow_left₀ (hL i).le (hLmajor i) a
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hBmajor i) hPow (pow_nonneg (hL i).le _) ((hB i).le.trans (hBmajor i)))
    (Nat.cast_nonneg _)

end

set_option maxSynthPendingDepth 4 in
set_option maxRecDepth 1000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 4000000 in
/-- One normalized minimal-link family and one smaller angular cover have exact
Sobolev lifts of the normalized covariant area. A single jet radius and a single
factorial derivative bound work for every chart in that cover. -/
theorem exists_normalizedMinimalLinkFamily_sobolevAreaCovectors_on_finite_cover
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) (m n : ℕ) (hs : finrank ℝ (Vec l) < 2 * (m : ℝ)) :
    let E := ↥(linkDegreeOneSubspace A k)
    let J := SimonAreaFirstJet E n d l
    ∃ (V : E → linkNormalHolderHeightSpace C α) (ρ : ℝ) (D : AnnularChartCover A)
      (t B L : ℝ) (F : Fin D.count → J → H^{(m : ℝ)}(Vec l)),
      let v := fun b => holderHeightSection C (V b)
      0 < ρ ∧ v 0 = 0 ∧ HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
      (∀ b ∈ ball 0 ρ, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧ isC2MinimalLinkGraph A (v b)) ∧
      0 < t ∧ 0 < B ∧ 0 < L ∧ ∀ i : Fin D.count,
        let S := ball (D.center i) (D.radius i)
        let density (x : Vec l) (j : J) := simonCovariantAreaFirstJetDensity A v hk (D.index i) x j
        F i 0 = 0 ∧ AnalyticOnNhd ℝ (F i) (ball 0 t) ∧ AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 t) ∧
        (∀ j ∈ ball 0 t, ∀ a : ℕ, ‖iteratedFDeriv ℝ a (fderiv ℝ (F i)) j‖ ≤ (a.factorial : ℝ) * (B * L ^ a)) ∧
        (∀ j ∈ ball 0 t, ∀ᵐ x ∂(volume : Measure (Vec l)).restrict S,
          inclusionLp (Nat.cast_nonneg m) (F i j) x = ((density x j - 1 : ℝ) : ℂ)) ∧
        ∀ j ∈ ball 0 t, ∀ x ∈ S, ∀ w : J,
          (chartBesselPointEvalL hs (Nat.cast_nonneg m) x (fderiv ℝ (F i) j w)).re = fderiv ℝ (density x) j w := by
  intro E J
  obtain ⟨V,ρ,hρ,hv₀,hV,hMinimal,hFields⟩ :=
    exists_normalizedMinimalLinkFamily_analyticDirectionPolarChartFields C hsphere hk hmin hα hα₁ hint
  let v (b : E) := holderHeightSection C (V b)
  obtain ⟨D,t,B,L,F,ht,hB,hL,hCov⟩ :=
    exists_sobolevAreaCovectors_on_finite_cover C hsphere hk hα₁.le m n hs
      isOpen_ball (mem_ball_self hρ) v hv₀ (hFields m)
  exact ⟨V,ρ,D,t,B,L,F,hρ,hv₀,hV,hMinimal,ht,hB,hL,hCov⟩

end Schauder.Analyticity
