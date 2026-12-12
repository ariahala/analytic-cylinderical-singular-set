import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHighComponents

/-! # Analyticity and affine pairing of the combined high source -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}


open private exists_highBaseCurrentRemainder_chartLift from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighBaseCurrentEstimate
open private eval_chart_differential from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRemainder

open private exists_analyticHighHeightRemainder exists_analyticAngularRemainder
  from Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonAnalyticMixedHighComponents

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option maxRecDepth 1800
set_option cleanup.letToHave false


private theorem analyticAt_comp_linear_zero {X E F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (h : AnalyticAt ℝ f 0) (L : X →L[ℝ] E) :
    AnalyticAt ℝ (f ∘ L) 0 := by
  have h' : AnalyticAt ℝ f (L 0) := by simpa only [map_zero] using h
  exact h'.comp (L.analyticAt 0)

private theorem analyticFlat_scaledEuler {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (m : ℕ) (M : Fin (n+1) → E → F)
    (ha : ∀ j, AnalyticAt ℝ (M j) 0) (hz : ∀ j, M j 0 = 0) (hd : ∀ j, fderiv ℝ (M j) 0 = 0) :
    let b := simonScaledEulerFlux m M (fun _ => 0)
    AnalyticAt ℝ b 0 ∧ b 0 = 0 ∧ fderiv ℝ b 0 = 0 := by
  intro b
  let Z := E × (Fin (n+1) → E)
  let P := ContinuousLinearMap.fst ℝ E (Fin (n+1) → E)
  let dir (j : Fin (n+1)) : Z →L[ℝ] E :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (Fin (n+1) → E))
  have term (j : Fin (n+1)) : AnalyticAt ℝ (fun z : Z => fderiv ℝ (M j) z.1 (z.2 j)) 0 := by
    let B := ContinuousLinearMap.id ℝ (E →L[ℝ] F)
    exact (B.analyticAt_bilinear _).comp (((analyticAt_comp_linear_zero (ha j).fderiv P).prod ((dir j).analyticAt 0)))
  refine ⟨?_,by simp [b,simonScaledEulerFlux,hz],?_⟩
  · let L := (m : ℝ) • ContinuousLinearMap.id ℝ F
    have h₀ : AnalyticAt ℝ (fun z : Z => (m : ℝ) • M 0 z.1) 0 :=
      (L.analyticAt _).comp (analyticAt_comp_linear_zero (ha 0) P)
    exact (h₀.add (Finset.analyticAt_fun_sum _ (fun j _ => term j))).sub analyticAt_const
  · apply ContinuousLinearMap.ext
    intro x
    rw [fderiv_simonScaledEulerFlux_zero m M (fun _ => 0)
      (fun j => (ha j).contDiffAt) (differentiableAt_const 0)]
    simp [hd]

private theorem analyticFlat_combine {X W Y E F G : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (B : X × W → E) (H : X → E) (N : Y → F) (D : F →L[ℝ] E) (Q : E →L[ℝ] G)
    (hb : AnalyticAt ℝ B 0) (hb₀ : B 0 = 0) (hb₁ : fderiv ℝ B 0 = 0)
    (hh : AnalyticAt ℝ H 0) (hh₀ : H 0 = 0) (hh₁ : fderiv ℝ H 0 = 0)
    (hn : AnalyticAt ℝ N 0) (hn₀ : N 0 = 0) (hn₁ : fderiv ℝ N 0 = 0) :
    let f := fun u : (X × W) × Y => Q (B u.1 + D (N u.2) - H u.1.1)
    AnalyticAt ℝ f 0 ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 := by
  intro f
  let p := ContinuousLinearMap.fst ℝ (X × W) Y
  let q := ContinuousLinearMap.snd ℝ (X × W) Y
  let a := (ContinuousLinearMap.fst ℝ X W).comp p
  refine ⟨(Q.analyticAt _).comp (((analyticAt_comp_linear_zero hb p).add
    ((D.analyticAt _).comp (analyticAt_comp_linear_zero hn q))).sub (analyticAt_comp_linear_zero hh a)),?_,?_⟩
  · simp [f,hb₀,hh₀,hn₀]
  · have hb' : HasFDerivAt (𝕜 := ℝ) B 0 (p 0) := by simpa only [map_zero p,hb₁] using hb.differentiableAt.hasFDerivAt
    have hn' : HasFDerivAt (𝕜 := ℝ) N 0 (q 0) := by simpa only [map_zero q,hn₁] using hn.differentiableAt.hasFDerivAt
    have hh' : HasFDerivAt (𝕜 := ℝ) H 0 (a 0) := by simpa only [map_zero a,hh₁] using hh.differentiableAt.hasFDerivAt
    have hB := hb'.comp 0 p.hasFDerivAt
    have hN := D.hasFDerivAt.comp 0 (hn'.comp 0 q.hasFDerivAt)
    have hH := hh'.comp 0 a.hasFDerivAt
    have hf := Q.hasFDerivAt.comp 0 ((hB.add hN).sub hH)
    exact hf.fderiv.trans (by simp)

private theorem exists_analyticHighAffinePairing
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hk : k = l+1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (hm : finrank ℝ (Vec l) < 2*(s : ℝ)) {ι : Type*} [Fintype ι]
    (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) :
    let X := SimonFluxChartInputs D ι s
    let Y := SimonFluxChartInputs D ι (s+1)
    let Z := X × (Fin (n+1) → X)
    let hm' : finrank ℝ (Vec l) < 2*((s+1 : ℕ) : ℝ) := by push_cast; linarith only [hm]
    ∃ (V : Z × Y → LinkSobolev A s) (δ : ℝ), 0 < δ ∧
      AnalyticAt ℝ V 0 ∧ V 0 = 0 ∧ fderiv ℝ V 0 = 0 ∧
      (∀ u, is_high_link_section A k (V u)) ∧
      ∀ (z : Z) (y : Y) (J : Fin D.count → Vec l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
        (dJ : Fin (n+1) → Fin D.count → Vec l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l),
        ‖z.1‖ < δ → ‖y‖ < δ → RepresentsTranslationJet D hm e z.1 J →
        (∀ j, RepresentsTranslationJet D hm e (z.2 j) (dJ j)) → RepresentsTranslationJet D hm' e y J →
        ∀ η : SmoothNormalSection A, is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
          letI := A.chartedSpace
          ⟪lowerLinkJet A (Nat.zero_le s) (V (z,y)), (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
            -(∑ i, ∫ x in ball (D.center i) (D.radius i),
              D.angularAdjointPartition i (A.param (D.index i) x) *
                ⟪simonHighAffineChartRemainder D v hk J dJ i x,(η.val (A.param (D.index i) x)).val⟫_ℝ) := by
  classical
  intro X Y Z hm'
  obtain ⟨r,F,hr,hF,hEval⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hmin hint s hm
  obtain ⟨r',F',hr',hF',hEval'⟩ :=
    hg.exists_translationSourceAreaLift_on_cover chart D hk hmin hint (s+1) hm'
  obtain ⟨M,t,ht,hM,hMe⟩ := exists_highBaseCurrentRemainder_chartLift D v hk hm e hr F hF hEval

  obtain ⟨N,tN,htN,haN,hN₀,hN₁,hNe⟩ := exists_analyticHighHeightRemainder D v hk hm e hr F hF hEval
  obtain ⟨G,tG,htG,haG,hG₀,hG₁,hGe⟩ :=
    exists_analyticAngularRemainder D hs v hk (s+1) hm' e hr' F' hF' hEval'
  obtain ⟨Q,hQ,hQval⟩ := D.exists_chartAdjointHighSobolevLift hs k hm
  let Dv := D.angularFluxDivergenceArrayCLM s
  let base := simonScaledEulerFlux (k-1) M (fun _ => 0)
  have hb := analyticFlat_scaledEuler (k-1) M (fun j => (hM j).1 0 (mem_ball_self ht))
    (fun j => (hM j).2.1) (fun j => (hM j).2.2)
  have h := analyticFlat_combine base N G Dv Q hb.1 hb.2.1 hb.2.2 haN hN₀ hN₁ haG hG₀ hG₁
  let δ := min t (min tN tG)
  have hδt : δ ≤ t := min_le_left _ _
  have hδN : δ ≤ tN := (min_le_right _ _).trans (min_le_left _ _)
  have hδG : δ ≤ tG := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨_,δ,lt_min ht (lt_min htN htG),h.1,h.2.1,h.2.2,fun x => hQ _,?_⟩
  · intro z y J dJ hz hy hu hd hw η hη
    rw [hQval]
    apply D.angularDivergenceHighL2CLM_pairing k hs hm _ _ _ η hη
    intro i x hx c
    have hx' := ball_subset_closedBall hx
    let eC := EuclideanSpace.single c (1:ℝ)
    let C j a := simonHighBaseCurrentRemainder (n := n) v hk j (D.index i) x a eC
    let W := H^{(s:ℝ)}(Vec l)
    let chartProj : (Fin D.count → Fin d → W) →L[ℝ] (Fin d → W) := ContinuousLinearMap.proj i
    let compProj : (Fin d → W) →L[ℝ] W := ContinuousLinearMap.proj c
    let realEval : W →L[ℝ] ℝ := Complex.reCLM.comp
      ((chartBesselPointEvalL hm (Nat.cast_nonneg s) x).restrictScalars ℝ)
    let ev := realEval.comp (compProj.comp chartProj)
    have evalM (j : Fin (n+1)) {z' : X} (hsmall : ‖z'‖ < t) {J'}
        (hrep : RepresentsTranslationJet D hm e z' J') : ev (M j z') = C j (J' i x) :=
      (hMe _ hsmall i c x hx' (hrep i x hx').1 j).trans (congrArg (C j) (hrep i x hx').2)
    have hM₀ := evalM 0 (hz.trans_le hδt) hu
    have hMd (j : Fin (n+1)) : ev (fderiv ℝ (M j) z.1 (z.2 j)) =
        lineDeriv ℝ (C j) (J i x) (dJ j i x) := by
      exact eval_chart_differential hm e ev (M j) i x (C j) (fun {_} hsmall {_} hrep => evalM j hsmall hrep)
        z.1 (z.2 j) (hz.trans_le hδt)
        ((hM j).1 _ (mem_ball_zero_iff.mpr (hz.trans_le hδt))).differentiableAt hu (hd j)
    have hb : ev (base z) = ((k-1 : ℕ) : ℝ) * C 0 (J i x) +
        ∑ j, lineDeriv ℝ (C j) (J i x) (dJ j i x) := by
      simp only [base,simonScaledEulerFlux,sub_zero,map_add,map_smul,map_sum,smul_eq_mul,hM₀,hMd]
    have ha : ev (Dv (G y)) = ∑ a : Fin l,
        lineDeriv ℝ (fun x' => simonHighAngularFluxRemainder v hk (D.index i) x' (J i x') a c) x
          (EuclideanSpace.single a 1) := by
      apply D.angularFluxDivergenceArrayCLM_eval_of_eq_on hm hm' (G y) i
        (fun a c' x' => simonHighAngularFluxRemainder v hk (D.index i) x' (J i x') a c') isOpen_ball hx _ c
      intro a c' x' hx'
      obtain ⟨hr,hj⟩ := hw i x' (ball_subset_closedBall hx')
      exact (hGe _ (hy.trans_le hδG) i a c' x' (ball_subset_closedBall hx') hr).trans
        (congrArg (fun j => simonHighAngularFluxRemainder v hk (D.index i) x' j a c') hj)
    have hn : ev (N z.1) = simonHighHeightValueRemainder v hk (D.index i) x (J i x) eC :=
      (hNe _ (hz.trans_le hδN) i c x hx' (hu i x hx').1).trans
        (congrArg (fun j => simonHighHeightValueRemainder v hk (D.index i) x j eC) (hu i x hx').2)
    change ev (base z + Dv (G y) - N z.1) = _
    rw [map_sub,map_add,hb,ha,hn]
    rfl

end
end Schauder.Analyticity
