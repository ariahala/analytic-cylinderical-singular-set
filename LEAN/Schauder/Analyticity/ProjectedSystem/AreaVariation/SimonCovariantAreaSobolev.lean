import Schauder.Analyticity.ProjectedSystem.AreaVariation.ChartNormalizedAreaCovectorSobolev
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCovariantChartFrame
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceEuclideanModelFrameSmooth
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SobolevChartAreaFromFrame

/-! # The exact normalized covariant Simon area in angular Sobolev spaces -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped BesselPotentialSpace ContDiff ENNReal InnerProductSpace NNReal Topology

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0} {Ω : Opens (Vec l)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1500000 in
/-- The actual normalized covariant chart density minus one admits a real analytic
angular Sobolev lift. Its derivative gives the exact pointwise area covector and
has a uniform factorial derivative bound on a smaller ball of independent jets. -/
theorem exists_analytic_simonCovariantAreaSobolev
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1) (i : Fin A.count)
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) (hs : finrank ℝ (Vec l) < 2 * (m : ℝ))
    {K S : Set (Vec l)} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hKS : K ⊆ (A.param i).source) (hΩK : (Ω : Set (Vec l)) ⊆ K) (hS : IsOpen S) (hSΩ : S ⊆ Ω)
    {χ : Vec l → ℝ} (hχ : ContDiff ℝ m χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω)
    (hOne : ∀ x ∈ S, χ x = 1)
    {U : Set E} (hU : IsOpen U) (hU₀ : (0 : E) ∈ U) (v : E → NormalSection Γ) (hv₀ : v 0 = 0)
    (D : E → CkHolderSpaceOn (m+1) α Ω (Vec d))
    (P : E → CkHolderSpaceOn (m+1) α Ω (Vec d →L[ℝ] Vec d))
    (hD : AnalyticOnNhd ℝ D U) (hP : AnalyticOnNhd ℝ P U)
    (hDrep : ∀ b ∈ U, ∀ x : Ω, D b x = linkDirection (v b) (A.param i x))
    (hPrep : ∀ b ∈ U, ∀ x : Ω, P b x = linkPolarNormalTransportAt (v b) (A.param i x)) :
    let J := SimonAreaFirstJet E n d l
    let ρ (x : Vec l) (j : J) := simonCovariantAreaFirstJetDensity A v hk i x j
    ∃ (r C L : ℝ) (F : J → H^{(m : ℝ)}(Vec l)), 0 < r ∧ 0 < C ∧ 0 < L ∧ F 0 = 0 ∧
      AnalyticOnNhd ℝ F (ball 0 r) ∧ AnalyticOnNhd ℝ (fderiv ℝ F) (ball 0 r) ∧
      (∀ j ∈ ball 0 r, ∀ a : ℕ, ‖iteratedFDeriv ℝ a (fderiv ℝ F) j‖ ≤ (a.factorial : ℝ) * (C * L ^ a)) ∧
      (∀ j ∈ ball 0 r, ∀ᵐ x ∂(volume : Measure (Vec l)).restrict S,
        inclusionLp (Nat.cast_nonneg m) (F j) x = ((ρ x j - 1 : ℝ) : ℂ)) ∧
      ∀ j ∈ ball 0 r, ∀ x ∈ S, ∀ w : J,
        (chartBesselPointEvalL hs (Nat.cast_nonneg m) x (fderiv ℝ F j w)).re = fderiv ℝ (ρ x) j w := by
  intro J ρ
  let Z : Set J := {j | j.1 ∈ U}
  have hZ : IsOpen Z := hU.preimage continuous_fst
  have hZ₀ : (0 : J) ∈ Z := hU₀
  let N₀ (x : Vec l) := (sphericalNormalFiber Γ (A.param i x)).starProjection
  let frame (j : J) (a : Fin (k+n)) (x : Vec l) :=
    simonSliceEuclideanJetFrame A v hk i x j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1
      ((fderiv ℝ N₀ x).flip j.2.2.2.1 + j.2.2.2.2.2) a
  obtain ⟨N,hN⟩ := exists_normalProjectionDeriv_chartField (m := m) hsphere i hK hKconv hKS hΩK hα
  obtain ⟨W,hW,hWRep⟩ := exists_analytic_simonCovariantChartFrame hk i hconv hα hU v D P hD hP hDrep hPrep N hN
  have hFrame (j : J) (hj : j ∈ Z) (a : Fin (k+n)) (x : Ω) : W j a x = frame j a x := hWRep j hj x a
  have hFrame₀ (x : Vec l) : (fun a => frame 0 a x) =
      simonSliceEuclideanJetFrame A v hk i x (0 : E) (0 : Point n →L[ℝ] Vec d) 0 0 0 0 := by
    funext a
    simp only [frame, Prod.fst_zero, Prod.snd_zero, map_zero, zero_add]
  have hSmooth (a : Fin (k+n)) : ContDiffOn ℝ (m + 1 : ℕ) (frame 0 a) (A.param i).source := by
    have h := (contDiffOn_pi.mp (contDiffOn_simonSliceEuclideanJetFrame_zero hsphere v hv₀ n hk i)) a
    apply (h.of_le (by simp)).congr
    intro x _
    exact congrFun (hFrame₀ x) a
  have hInd (x : Vec l) (hx : x ∈ (A.param i).source) : LinearIndependent ℝ (fun a => frame 0 a x) := by
    rw [hFrame₀ x]
    exact linearIndependent_simonSliceEuclideanJetFrame_zero hsphere v hv₀ n hk i hx
  obtain ⟨T,hT⟩ := exists_holderChartCutoffToBessel (α := α) Ω hχ hχc hχΩ
  have hDim : (l : ℝ) < 2 * m := by simpa using hs
  obtain ⟨r,G,aInv,hr,hrZ,hG₀,hG,haInv,hGRep⟩ := exists_analytic_sobolevChartArea_of_Holder_frame
    hconv hΩK hKS hK hKconv (A.param i).open_source hα hS hSΩ hDim T χ hT hOne hZ hZ₀ W hW frame hFrame hSmooth hInd
  let c (j : J) (x : Vec l) := (Matrix.gram ℝ (fun a => frame j a x)).det
  let κ (x : Vec l) : ℂ := ((Real.sqrt (c 0 x))⁻¹ : ℝ)
  let UArea (j : J) (x : Vec l) : ℂ := ((Real.sqrt (c j x) - Real.sqrt (c 0 x) : ℝ) : ℂ)
  let NormArea (j : J) (x : Vec l) : ℂ := ((ρ x j - 1 : ℝ) : ℂ)
  have hc (j : J) (hj : j ∈ Z) : ContinuousOn (c j) S := by
    have hcol (a : Fin (k+n)) : ContinuousOn (frame j a) S :=
      ((W j a).contDiffOn (fun x => (hFrame j hj a x).symm)).continuousOn.mono hSΩ
    have hInner (a b : Fin (k+n)) : ContinuousOn (fun x => inner ℝ (frame j a x) (frame j b x)) S :=
      (hcol a).inner (hcol b)
    simp only [c, Matrix.det_apply', Matrix.gram_apply]
    exact continuousOn_finsetSum _ (fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd Finset.univ (fun a _ => hInner (σ a) a)))
  have hc₀ (x : Vec l) (hx : x ∈ S) : c 0 x = (linkChartMetric (A.param i) x).det := by
    change (Matrix.gram ℝ (fun a => frame 0 a x)).det = _
    rw [hFrame₀ x]
    exact det_gram_simonSliceEuclideanJetFrame_zero hsphere v hv₀ n hk i (hKS (hΩK (hSΩ hx)))
  have hpos (x : Vec l) (hx : x ∈ S) : 0 < Real.sqrt (c 0 x) := by
    rw [hc₀ x hx]
    exact regularChartJacobian_pos _ (A.regular_param i x (hKS (hΩK (hSΩ hx))))
  have hκ : ContinuousOn κ S := Complex.continuous_ofReal.comp_continuousOn
    ((Real.continuous_sqrt.comp_continuousOn (hc 0 hZ₀)).inv₀ (fun x hx => (hpos x hx).ne'))
  have hURep (j : J) (hj : j ∈ ball 0 r) : ContinuousOn (UArea j) S ∧
      (inclusionLp (Nat.cast_nonneg m) (G j) : Vec l → ℂ) =ᵐ[(volume : Measure (Vec l)).restrict S] UArea j :=
    ⟨Complex.continuous_ofReal.comp_continuousOn
        ((Real.continuous_sqrt.comp_continuousOn (hc j (hrZ hj))).sub (Real.continuous_sqrt.comp_continuousOn (hc 0 hZ₀))),
      hGRep j hj⟩
  have hNorm (j : J) (x : Vec l) (hx : x ∈ S) : κ x * UArea j x = NormArea j x := by
    dsimp only [κ, UArea, NormArea]
    rw [← Complex.ofReal_mul]
    congr 1
    have heq : ρ x j = Real.sqrt (c j x) / Real.sqrt (c 0 x) := by
      rw [hc₀ x hx]
      rfl
    rw [heq, div_eq_mul_inv, mul_sub, mul_comm ((Real.sqrt (c 0 x))⁻¹), inv_mul_cancel₀ (hpos x hx).ne']
  let F := chartSobolevNormalizedAreaIncrement hs aInv G
  obtain ⟨hF,hRep⟩ := analyticOnNhd_normalizedChartAreaLift hs (Nat.cast_nonneg m) hG aInv κ hκ haInv UArea hURep
  have hNRep (j : J) (hj : j ∈ ball 0 r) : ContinuousOn (NormArea j) S ∧
      (inclusionLp (Nat.cast_nonneg m) (F j) : Vec l → ℂ) =ᵐ[(volume : Measure (Vec l)).restrict S] NormArea j := by
    refine ⟨(hRep j hj).1.congr (fun x hx => (hNorm j x hx).symm),?_⟩
    filter_upwards [(hRep j hj).2, ae_restrict_mem hS.measurableSet] with x hx hxS
    exact hx.trans (hNorm j x hxS)
  obtain ⟨t,C,L,ht,hC,hL,htsub,hAnalytic,hBound,hEval⟩ := exists_analytic_chartAreaCovector_of_areaLift
    hs (Nat.cast_nonneg m) isOpen_ball (mem_ball_self hr) hS hF NormArea hNRep
  refine ⟨t,C,L,F,ht,hC,hL,by simp only [F, chartSobolevNormalizedAreaIncrement, hG₀, map_zero],
    hF.mono htsub,hAnalytic,hBound,fun j hj => (hNRep j (htsub hj)).2,?_⟩
  intro j hj x hx w
  have hjr := htsub hj
  have hPoint := analyticAt_of_chartBesselContinuousRep hs (Nat.cast_nonneg m)
    (isOpen_ball.mem_nhds hjr) hS hx (hF j hjr) hNRep
  have hReal := ((Complex.reCLM.hasFDerivAt.comp j hPoint.differentiableAt.hasFDerivAt).add_const 1)
  have hDensity : HasFDerivAt (ρ x) (Complex.reCLM.comp (fderiv ℝ (fun j => NormArea j x) j)) j := by
    convert hReal using 1
    funext u
    simp [NormArea]
  rw [← hEval j hj x hx w, hDensity.fderiv]
  rfl

end Schauder.Analyticity
