import Schauder.Analyticity.ProjectedSystem.HighMode.SimonChartAdjointSobolevCutoff
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceL2
import Schauder.Geometry.Link.Sobolev.LinkSobolevLiftOfDense
import Schauder.Geometry.Link.Sobolev.LinkSupportedChartSobolevBound
import Schauder.Geometry.Link.Sobolev.LinkSchwartzRealNormalMultiplier
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartTest

/-! # The angular chart assembly in the intrinsic Sobolev space -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff SchwartzMap Topology

noncomputable section

variable {l d s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

open private angularDivergenceArrayEval angularDivergenceAssemblyLinear from
  Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceL2
open private chartBesselPointEvalL_toSchwartz from
  Schauder.Analyticity.ProjectedSystem.HighMode.SimonSobolevChartJetCoordinates

private abbrev scalarSchwartzBessel (l s : ℕ) :=
  SchwartzMap.toBesselPotentialSpaceCLM (E := Vec l) (F := ℂ) (s : ℝ) 2

private def realSchwartzChartVector (z : Fin d → 𝓢(Vec l,ℂ)) (x : Vec l) : Vec d :=
  WithLp.toLp 2 fun c => (z c x).re

private theorem contDiff_realSchwartzChartVector (z : Fin d → 𝓢(Vec l,ℂ)) :
    ContDiff ℝ ∞ (realSchwartzChartVector z) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.contDiff.comp
  exact contDiff_pi.mpr fun c => Complex.reCLM.contDiff.comp (z c).smooth'

private theorem angularDivergenceArrayEval_schwartz (hm : finrank ℝ (Vec l) < 2 * (s : ℝ))
    (z : Fin d → 𝓢(Vec l,ℂ)) (x : Vec l) :
    angularDivergenceArrayEval hm x (fun c => scalarSchwartzBessel l s (z c)) =
      realSchwartzChartVector z x := by
  ext c
  exact congrArg Complex.re (chartBesselPointEvalL_toSchwartz hm (z c) x)

omit [CompactSpace Γ] in
private theorem exists_chartSchwartzNormalSection (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin D.count)
    (weight : Vec l → ℝ) (hWeight : ContDiff ℝ ∞ weight)
    (hWeightK : tsupport weight ⊆ closedBall (D.center i) (D.radius i))
    (hWeighteq : ∀ x ∈ (A.param (D.index i)).source, weight x =
      D.angularAdjointPartition i (A.param (D.index i) x) /
        Real.sqrt (linkChartMetric (A.param (D.index i)) x).det)
    (z : Fin d → 𝓢(Vec l,ℂ)) :
    ∃ u : SmoothNormalSection A,
      (∀ θ, (u.val θ).val = D.angularDivergencePiece i (D.angularAdjointPartition i)
        (realSchwartzChartVector z) θ) ∧
      (∀ x ∈ (A.param (D.index i)).source, (u.val (A.param (D.index i) x)).val =
        (weight x • (sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection)
          (realSchwartzChartVector z x)) ∧
      ∀ θ ∉ A.param (D.index i) '' closedBall (D.center i) (D.radius i), (u.val θ).val = 0 := by
  let e := A.param (D.index i)
  let K := closedBall (D.center i) (D.radius i)
  let φ (x : Vec l) := weight x • realSchwartzChartVector z x
  have hφ : ContDiff ℝ ∞ φ := hWeight.smul (contDiff_realSchwartzChartVector z)
  have hφK : tsupport φ ⊆ K := (tsupport_smul_subset_left _ _).trans hWeightK
  have hK : K ⊆ e.source := closedBall_subset_simonAngularSource D i
  have hφc : HasCompactSupport φ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport φ) hφK
  obtain ⟨u, hu, hzero⟩ :=
    A.exists_smoothNormalSection_chart_test hs (D.index i) φ hφ hφc (hφK.trans hK)
  have hvalue (x : Vec l) (hx : x ∈ e.source) :
      (u.val (e x)).val = (weight x • (sphericalNormalFiber Γ (e x)).starProjection)
        (realSchwartzChartVector z x) := by
    rw [hu x hx, show φ x = weight x • realSchwartzChartVector z x from rfl, map_smul]
    rfl
  refine ⟨u, ?_, hvalue, fun θ hθ => hzero θ fun h => hθ (image_mono hφK h)⟩
  intro θ
  by_cases hθ : θ ∈ e.target
  · let x := e.symm θ
    have hx : x ∈ e.source := e.map_target hθ
    rw [← e.right_inv hθ, hvalue x hx, hWeighteq x hx]
    change _ = (D.angularAdjointPartition i (e x) /
      Real.sqrt (linkChartMetric e (e.symm (e x))).det) •
        (sphericalNormalFiber Γ (e x)).starProjection (realSchwartzChartVector z (e.symm (e x)))
    rw [e.left_inv hx]
    rfl
  · have ht : θ ∉ e '' tsupport φ := by
      rintro ⟨x, hx, rfl⟩
      exact hθ (e.map_source (hK (hφK hx)))
    have hρ : D.angularAdjointPartition i θ = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro h
      obtain ⟨x, hx, rfl⟩ := D.angularAdjointPartition_subordinate i h
      exact hθ (e.map_source (hK (ball_subset_closedBall hx)))
    simp [hzero θ ht, AnnularChartCover.angularDivergencePiece, hρ]

/-- The negative normal partition sum acts boundedly in intrinsic angular
Sobolev order `s`. Its order-zero value is exactly the continuous-field assembly. -/
theorem AnnularChartCover.exists_chartAdjointSobolevLift (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hm : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    ∃ T : (Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)) →L[ℝ] LinkSobolev A s,
      ∀ f, lowerLinkJet A (Nat.zero_le s) (T f) =
        linkContinuousJetL A (D.angularDivergenceAdjointCLM hs hm f) := by
  classical
  let E := Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)
  let X := Fin D.count → Fin d → 𝓢(Vec l,ℂ)
  let S := (scalarSchwartzBessel l s).restrictScalars ℝ
  let J : X →ₗ[ℝ] E :=
    { toFun := fun z i c => S (z i c)
      map_add' := fun x y => funext fun i => funext fun c => S.map_add (x i c) (y i c)
      map_smul' := fun a x => funext fun i => funext fun c => S.map_smul a (x i c) }
  have hdS : DenseRange S := SchwartzMap.denseRange_toBesselPotentialSpaceCLM (s : ℝ) (by simp)
  have hJ : DenseRange J := DenseRange.piMap fun _ => DenseRange.piMap fun _ => hdS
  choose weight hWeight hWeightK hWeighteq using D.exists_chartAdjointSobolevCutoff
  let K (i : Fin D.count) := closedBall (D.center i) (D.radius i)
  have hK (i : Fin D.count) : K i ⊆ (A.param (D.index i)).source :=
    closedBall_subset_simonAngularSource D i
  let M (i : Fin D.count) (x : Vec l) :=
    weight i x • (sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection
  have hM (i : Fin D.count) : ContDiff ℝ ∞ (M i) :=
    LinkAtlas.contDiff_chartSupportedNormalProjection A hs (D.index i) (weight i)
      (hWeight i) ((hWeightK i).trans (hK i))
  have hMc (i : Fin D.count) : HasCompactSupport (M i) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_smul_subset_left _ _).trans (hWeightK i))
  choose C hC hMul using fun i => exists_schwartz_realNormalMultiplier s hm (M i) (hM i) (hMc i)
  choose c hc hNorm using fun i =>
    A.exists_norm_sq_smoothLinkSobolev_le_of_supported_schwartz_chart hs (D.index i) s
      (isCompact_closedBall _ _) (hK i)
  let C₀ (i : Fin D.count) := Real.sqrt (c i) * C i
  have hC₀ (i : Fin D.count) : 0 ≤ C₀ i := mul_nonneg (Real.sqrt_nonneg _) (hC i)
  let L : E →L[ℝ] LinkJetL2 A 0 := (linkContinuousJetL A).comp (D.angularDivergenceAdjointCLM hs hm)
  suffices hLift : ∀ z : X, ∃ u : LinkSobolev A s,
      lowerLinkJet A (Nat.zero_le s) u = L (J z) ∧
        ‖u‖ ≤ (∑ i, C₀ i) * ‖J z‖ by
    obtain ⟨T, _, hT⟩ := exists_linkSobolevLift_of_dense hs J hJ L
      (Finset.sum_nonneg fun i _ => hC₀ i) hLift
    exact ⟨T, hT⟩
  intro z
  choose u hu hValue hZero using fun i =>
    exists_chartSchwartzNormalSection D hs i (weight i) (hWeight i) (hWeightK i) (hWeighteq i) (z i)
  choose Z hZ _ hZNorm using fun i => hMul i (z i)
  let f (i : Fin D.count) := smoothLinkSobolev A hs s (u i)
  let W (i : Fin D.count) := simonJacobiFixedField A (u i)
  refine ⟨-(∑ i, f i), ?_, ?_⟩
  · have hField : D.angularDivergenceAdjointCLM hs hm (J z) = -(∑ i, W i) := by
      ext θ : 1
      change -(∑ i, D.angularDivergencePiece i (D.angularAdjointPartition i)
        (fun x => angularDivergenceArrayEval hm x (J z i)) θ) = (-(∑ i, W i)) θ
      simp only [ContinuousMap.neg_apply, ContinuousMap.sum_apply, neg_inj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (fun x => angularDivergenceArrayEval hm x (J z i)) = realSchwartzChartVector (z i)
        from funext (angularDivergenceArrayEval_schwartz hm (z i))]
      exact (hu i θ).symm
    let lower : LinkSobolev A s →L[ℝ] LinkJetL2 A 0 :=
      (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))
    change lower (-(∑ i, f i)) = linkContinuousJetL A (D.angularDivergenceAdjointCLM hs hm (J z))
    rw [hField, map_neg, map_neg, map_sum, map_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_)
    calc
      _ = lowerLinkJet A (Nat.zero_le s) (f i) := lowerLinkSobolevCLM_val A (Nat.zero_le s) (f i)
      _ = (smoothLinkSobolev A hs 0 (u i)).val := lowerLinkJet_smoothLinkSobolev A hs (Nat.zero_le s) _
      _ = _ := (linkContinuousJetL_eq_smoothLinkSobolev A hs (u i) (W i) (fun _ => rfl)).symm
  · rw [norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hSq : ‖f i‖ ^ 2 ≤ c i * ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (Z i)‖ ^ 2 := by
      apply hNorm i (u i) (Z i) (hZero i)
      intro x hx
      filter_upwards [(A.param (D.index i)).open_source.mem_nhds (hK i hx)] with y hy
      exact (hZ i y).trans (congrArg euclideanOfReal (hValue i y hy).symm)
    have hRoot : ‖f i‖ ≤ Real.sqrt (c i) * ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 (Z i)‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
      rw [mul_pow, Real.sq_sqrt (hc i)]
      exact hSq
    have hi : ‖(fun c => scalarSchwartzBessel l s (z i c))‖ ≤ ‖J z‖ :=
      norm_le_pi_norm (J z) i
    calc
      _ ≤ Real.sqrt (c i) * (C i * ‖(fun c => scalarSchwartzBessel l s (z i c))‖) :=
        hRoot.trans (mul_le_mul_of_nonneg_left (hZNorm i) (Real.sqrt_nonneg _))
      _ ≤ C₀ i * ‖J z‖ := by
        change _ ≤ (Real.sqrt (c i) * C i) * ‖J z‖
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi (hC i)) (Real.sqrt_nonneg _)

end
end Schauder.Analyticity
