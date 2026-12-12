import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevAssembly
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceFullMoment

/-! # The high Taylor remainder on compatible chart jets

The base balance uses a first jet and its weighted base derivative at order
`s`. The angular divergence uses the same first jet at order `s+1`.
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private exists_highHeightValueRemainder_chartEstimate from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighHeightValueEstimate
open private exists_highBaseCurrentRemainder_chartLift eval_simonScaledEulerFlux_of_eventuallyEq
  from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighBaseCurrentEstimate
open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples
open private cylHolder_neg_eq from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevAssembly
open private fluxHolder_comp from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxOnCover

private theorem cylHolder_three_remainders {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (f g h : Point n → E) {a b c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hf : cylHolder α R f ≤ ENNReal.ofReal (a*t))
    (hg : cylHolder α R g ≤ ENNReal.ofReal (b*t))
    (hh : cylHolder α R h ≤ ENNReal.ofReal (c*t)) :
    cylHolder α R (f + g - h) ≤ ENNReal.ofReal (((a+b)+c)*t) := by
  rw [sub_eq_add_neg, add_mul, add_mul,
    ENNReal.ofReal_add (add_nonneg (mul_nonneg ha ht) (mul_nonneg hb ht)) (mul_nonneg hc ht),
    ENNReal.ofReal_add (mul_nonneg ha ht) (mul_nonneg hb ht)]
  refine (cylHolder_add_le α R _ _).trans ?_
  rw [cylHolder_neg_eq]
  exact add_le_add ((cylHolder_add_le α R _ _).trans (add_le_add hf hg)) hh

private theorem cylHolder_const_le {E : Type*} [NormedAddCommGroup E] (z : E) (B : ℝ)
    (hz : ‖z‖ ≤ B) : cylHolder 0 2 (fun _ : Point n => z) ≤ ENNReal.ofReal B := by
  simp only [cylHolder,sub_self,norm_zero,zero_div,ENNReal.ofReal_zero,ENNReal.iSup_zero,add_zero,cylSup]
  exact iSup_le fun _ => ENNReal.ofReal_le_ofReal hz

private theorem continuousAt_of_cylHolder_difference {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (f : E → F) {r C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (B : ℝ), 0 ≤ B → B < r → ∀ (u w : Point n → E) (Δ : ℝ), 0 ≤ Δ →
      cylHolder 0 2 u ≤ ENNReal.ofReal B → cylHolder 0 2 w ≤ ENNReal.ofReal B →
      cylHolder 0 2 (fun p => u p - w p) ≤ ENNReal.ofReal Δ →
      cylHolder 0 2 (fun p => f (u p) - f (w p)) ≤ ENNReal.ofReal (C*B*Δ))
    {x : E} (hx : ‖x‖ < r) : ContinuousAt f x := by
  obtain ⟨B,hxB,hBr⟩ := exists_between hx
  have hB := (norm_nonneg x).trans hxB.le
  apply continuousAt_of_locally_lipschitz (sub_pos.mpr hxB) (C*B)
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  rw [dist_eq_norm]
  have hyB : ‖y‖ ≤ B := (norm_le_norm_sub_add y x).trans (by linarith only [hy])
  let p : Point n := (1,0)
  have hp : p ∈ cylinder n 2 := ⟨⟨by norm_num [p],by norm_num [p]⟩,mem_ball_self (by norm_num)⟩
  exact norm_le_of_tripleHolder hp (mul_nonneg (mul_nonneg hC hB) (norm_nonneg _))
    (h B hB hBr (fun _ => y) (fun _ => x) ‖y-x‖ (norm_nonneg _)
      (cylHolder_const_le y B hyB) (cylHolder_const_le x B hxB.le) (cylHolder_const_le _ _ le_rfl))

private theorem continuousAt_chart_sum {X Y W E F G : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : E →L[ℝ] F) (D : G →L[ℝ] E) (b : X × W → E) (a : Y → G) (h : X → E)
    {z : X × W} {y : Y} (hb : ContinuousAt b z) (ha : ContinuousAt a y)
    (hh : ContinuousAt h z.1) :
    ContinuousAt (fun p : (X × W) × Y => Q (b p.1 + D (a p.2) - h p.1.1)) (z,y) := by
  have h₁ : ContinuousAt (fun p : (X × W) × Y => b p.1) (z,y) := hb.comp continuousAt_fst
  have h₂ : ContinuousAt (fun p : (X × W) × Y => D (a p.2)) (z,y) :=
    D.continuous.continuousAt.comp (ha.comp continuousAt_snd)
  have hproj : Continuous (fun p : (X × W) × Y => p.1.1) := continuous_fst.comp continuous_fst
  have h₃ : ContinuousAt (fun p : (X × W) × Y => h p.1.1) (z,y) :=
    ContinuousAt.comp' (f := fun p : (X × W) × Y => p.1.1) (x := (z,y)) hh hproj.continuousAt
  exact Q.continuous.continuousAt.comp ((h₁.add h₂).sub h₃)

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option maxRecDepth 1800
set_option cleanup.letToHave false

omit [CompactSpace Γ] in
private theorem representsTranslationJet_add {ι : Type*} [Fintype ι]
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {D : AnnularChartCover A}
    {hm : finrank ℝ (Vec l) < 2*(s : ℝ)} {e : ι → SimonAreaFirstJet P n d l}
    {z w : SimonFluxChartInputs D ι s} {J K : Fin D.count → Vec l → SimonAreaFirstJet P n d l}
    (hz : RepresentsTranslationJet D hm e z J) (hw : RepresentsTranslationJet D hm e w K) :
    RepresentsTranslationJet D hm e (z+w) (fun i x => J i x + K i x) := by
  intro i x hx
  obtain ⟨az,bz⟩ := hz i x hx
  obtain ⟨aw,bw⟩ := hw i x hx
  constructor
  · intro a
    simp only [Pi.add_apply,map_add,Complex.add_re,Complex.ofReal_add,az,aw]
  · change chartBesselRealJet hm (Nat.cast_nonneg s) e ((z+w) i) x = J i x + K i x
    rw [← bz,← bw]
    simp only [chartBesselRealJet,Pi.add_apply,map_add,Complex.add_re,add_smul,Finset.sum_add_distrib]

private theorem eval_current_differential_of_affine_path
    {X Y P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ev : Y →L[ℝ] ℝ) (M : X → Y) (F : P → ℝ) {z dz : X} {u du : P}
    (hd : DifferentiableAt ℝ M z)
    (h : (fun t : ℝ => ev (M (z + t • dz))) =ᶠ[𝓝 0] fun t => F (u + t • du)) :
    ev (fderiv ℝ M z dz) = lineDeriv ℝ F u du := by
  have he := ev.hasFDerivAt.comp z hd.hasFDerivAt
  calc
    ev (fderiv ℝ M z dz) = fderiv ℝ (ev ∘ M) z dz := congrArg (fun L : X →L[ℝ] ℝ => L dz) he.fderiv.symm
    _ = lineDeriv ℝ (ev ∘ M) z dz := he.differentiableAt.lineDeriv_eq_fderiv.symm
    _ = _ := h.deriv_eq

private theorem eventually_norm_affine_lt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} (w : E) {r : ℝ} (hz : ‖z‖ < r) :
    ∀ᶠ t : ℝ in 𝓝 0, ‖z + t • w‖ < r := by
  have h : Continuous (fun t : ℝ => ‖z + t • w‖) := (continuous_const.add
    (continuous_id.smul continuous_const)).norm
  have h₀ : ‖z + (0:ℝ) • w‖ < r := by simpa only [zero_smul,add_zero] using hz
  exact h.continuousAt (x := 0) (Iio_mem_nhds h₀)

omit [CompactSpace Γ] in
private theorem eval_chart_differential {ι : Type*} [Fintype ι] {D : AnnularChartCover A}
    (hm : finrank ℝ (Vec l) < 2*(s : ℝ)) (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ev : Y →L[ℝ] ℝ)
    (M : SimonFluxChartInputs D ι s → Y) (i : Fin D.count) (x : Vec l)
    (C : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l → ℝ)
    {t : ℝ} (he : ∀ {z : SimonFluxChartInputs D ι s}, ‖z‖ < t → ∀ {J},
      RepresentsTranslationJet D hm e z J → ev (M z) = C (J i x))
    (z dz : SimonFluxChartInputs D ι s) {J dJ} (hz : ‖z‖ < t)
    (hM : DifferentiableAt ℝ M z) (hu : RepresentsTranslationJet D hm e z J)
    (hd : RepresentsTranslationJet D hm e dz dJ) :
    ev (fderiv ℝ M z dz) = lineDeriv ℝ C (J i x) (dJ i x) := by
  apply eval_current_differential_of_affine_path ev M C hM
  have hnear := eventually_norm_affine_lt dz hz
  filter_upwards [hnear] with r hr
  have hpath : RepresentsTranslationJet D hm e (z + r • dz)
      (fun i x => J i x + r • dJ i x) := representsTranslationJet_add hu (hd.smul r)
  exact he (z := z + r • dz) hr (J := fun i x => J i x + r • dJ i x) hpath

/-- The signed chart density read directly from the first jet and its weighted
base directions. The base term differentiates the finite-dimensional current
along an affine line in jet space. -/
def simonHighAffineChartRemainder (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l+1)
    (J : Fin D.count → Vec l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
    (dJ : Fin (n+1) → Fin D.count → Vec l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
    (i : Fin D.count) (x : Vec l) : Vec d :=
  WithLp.toLp 2 fun c : Fin d =>
    let C j z := simonHighBaseCurrentRemainder (n := n) v hk j (D.index i) x z (EuclideanSpace.single c 1)
    ((k-1 : ℕ) : ℝ) * C 0 (J i x) + (∑ j, lineDeriv ℝ (C j) (J i x) (dJ j i x)) +
      (∑ a : Fin l, lineDeriv ℝ (fun y => simonHighAngularFluxRemainder v hk (D.index i) y
        (J i y) a c) x (EuclideanSpace.single a 1)) -
      simonHighHeightValueRemainder v hk (D.index i) x (J i x) (EuclideanSpace.single c 1)

/-- The signed high chart remainder has radius-uniform quadratic and difference
bounds on chart inputs. If the two jet arrays represent the physical first jet
and the base array represents its weighted derivative, the lift has the exact
signed pairing against every smooth high test. -/
theorem HasSimonGaugeModelGeometry.exists_highSobolevTaylor_with_affinePairing
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hv : v 0 = 0) (hk : k = l+1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (hm : finrank ℝ (Vec l) < 2*(s : ℝ)) {ι : Type*} [Fintype ι]
    (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) :
    let X := SimonFluxChartInputs D ι s
    let Y := SimonFluxChartInputs D ι (s+1)
    let Z := X × (Fin (n+1) → X)
    let hm' : finrank ℝ (Vec l) < 2*((s+1 : ℕ) : ℝ) := by push_cast; linarith only [hm]
    ∃ V : Z → Y → LinkSobolev A s, ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ),
      (∀ z y, is_high_link_section A k (V z y)) ∧
      (∀ z y, ‖z.1‖ < δ → ‖y‖ < δ → ContinuousAt (fun zy : Z × Y => V zy.1 zy.2) (z,y)) ∧
      (∀ (α : ℝ≥0) (R B Δ : ℝ) (u z : Point n → Z) (w y : Point n → Y),
        0 ≤ B → B < δ → 0 ≤ Δ →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R z ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => u p - z p) ≤ ENNReal.ofReal Δ →
        cylHolder α R w ≤ ENNReal.ofReal B → cylHolder α R y ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => w p - y p) ≤ ENNReal.ofReal Δ →
        cylHolder α R (fun p => V (u p) (w p)) ≤ ENNReal.ofReal (C*B^2) ∧
        cylHolder α R (fun p => V (u p) (w p) - V (z p) (y p)) ≤ ENNReal.ofReal (C*B*Δ)) ∧
      (∀ (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
        (H : Point n → C(Γ,Vec d)) (u : Point n → Z) (w : Point n → Y) (p : Point n),
        (∀ᶠ q in 𝓝 p, ‖(u q).1‖ < δ ∧ RepresentsTranslationJet D hm e (u q).1
          (fun i x => simonTranslationCovariantTrialJet A a b H q (D.index i) x)) →
        ‖w p‖ < δ → RepresentsTranslationJet D hm' e (w p)
          (fun i x => simonTranslationCovariantTrialJet A a b H p (D.index i) x) →
        DifferentiableAt ℝ (fun q => (u q).1) p →
        (∀ j, (u p).2 j = p.1 • dirDeriv (coordDir n j) (fun q => (u q).1) p) →
        ∀ η : SmoothNormalSection A,
          is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
          letI := A.chartedSpace
          ⟪lowerLinkJet A (Nat.zero_le s) (V (u p) (w p)), (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
            -(∑ i, ∫ x in ball (D.center i) (D.radius i),
              D.angularAdjointPartition i (A.param (D.index i) x) *
                ⟪simonHighCombinedChartRemainder v hk a b H p (D.index i) x,
                  (η.val (A.param (D.index i) x)).val⟫_ℝ)) ∧
      ∀ (z : Z) (y : Y) (J : Fin D.count → Vec l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
        (dJ : Fin (n+1) → Fin D.count → Vec l → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l),
        ‖z.1‖ < δ → ‖y‖ < δ → RepresentsTranslationJet D hm e z.1 J →
        (∀ j, RepresentsTranslationJet D hm e (z.2 j) (dJ j)) → RepresentsTranslationJet D hm' e y J →
        ∀ η : SmoothNormalSection A, is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
          letI := A.chartedSpace
          ⟪lowerLinkJet A (Nat.zero_le s) (V z y), (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
            -(∑ i, ∫ x in ball (D.center i) (D.radius i),
              D.angularAdjointPartition i (A.param (D.index i) x) *
                ⟪simonHighAffineChartRemainder D v hk J dJ i x,(η.val (A.param (D.index i) x)).val⟫_ℝ) := by
  classical
  intro X Y Z hm'
  obtain ⟨r,F,hr,hF,hEval⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hmin hint s hm
  obtain ⟨r',F',hr',hF',hEval'⟩ :=
    hg.exists_translationSourceAreaLift_on_cover chart D hk hmin hint (s+1) hm'
  obtain ⟨M,t,ht,hM,hMe⟩ := exists_highBaseCurrentRemainder_chartLift D v hk hm e hr F hF hEval
  obtain ⟨N,cN,hcN,tN,htN,hNe,hN⟩ :=
    exists_highHeightValueRemainder_chartEstimate D v hk hm e hr F hF hEval
  obtain ⟨G⟩ := exists_simonAngularFluxEstimate_of_areaLift D hs v hv hk (s+1) hm' e hr' F' hF' hEval'
  obtain ⟨cM,hcM,tM,htM,hMb⟩ := exists_simonScaledEulerFlux_flat_cylHolder_le (k-1) M
    (fun j => ((hM j).1 0 (mem_ball_self ht)).contDiffAt) (fun j => (hM j).2.1) (fun j => (hM j).2.2)
  obtain ⟨Q,hQ,hQval⟩ := D.exists_chartAdjointHighSobolevLift hs k hm
  let Dv := D.angularFluxDivergenceArrayCLM s
  let base := simonScaledEulerFlux (k-1) M (fun _ => 0)
  let arr (z : Z) (y : Y) := base z + Dv (G.remainder y) - N z.1
  let cG := ‖Dv‖*G.bound
  have hcG : 0 ≤ cG := mul_nonneg Dv.opNorm_nonneg G.bound_nonneg
  let δ := min (min t tM) (min tN G.radius)
  have hδt : δ ≤ t := (min_le_left _ _).trans (min_le_left _ _)
  have hδM : δ ≤ tM := (min_le_left _ _).trans (min_le_right _ _)
  have hδN : δ ≤ tN := (min_le_right _ _).trans (min_le_left _ _)
  have hδG : δ ≤ G.radius := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨fun z y => Q (arr z y), ‖Q‖*((cM+cG)+cN),
    mul_nonneg Q.opNorm_nonneg (add_nonneg (add_nonneg hcM hcG) hcN), δ,
    lt_min (lt_min ht htM) (lt_min htN G.radius_pos), fun z y => hQ _, ?_, ?_, ?_, ?_⟩
  · intro z y hz hy
    have hn := continuousAt_of_cylHolder_difference (n := n) N hcN
      (fun B hB ht => (hN 0 2 B hB ht).2) (hz.trans_le hδN)
    have hg' := continuousAt_of_cylHolder_difference (n := n) G.remainder G.bound_nonneg
      (fun B hB ht u w Δ hΔ hu hw huw => (G.difference 0 2 B Δ hB ht hΔ u w hu hw huw).2)
      (hy.trans_le hδG)
    have hbase : ContinuousAt base z := by
      have hj (j : Fin (n+1)) : ContDiffAt ℝ 1 (M j) z.1 :=
        ((hM j).1 z.1 (mem_ball_zero_iff.mpr (hz.trans_le hδt))).contDiffAt
      have hd (j : Fin (n+1)) : ContinuousAt (fun z' : Z => fderiv ℝ (M j) z'.1 (z'.2 j)) z :=
        (((hj j).continuousAt_fderiv one_ne_zero).comp continuousAt_fst).clm_apply ((continuous_apply j).continuousAt.comp continuousAt_snd)
      let scalar := ((k-1 : ℕ) : ℝ) • ContinuousLinearMap.id ℝ (Fin D.count → Fin d → H^{(s:ℝ)}(Vec l))
      have h₀ : ContinuousAt (fun z' : Z => ((k-1 : ℕ) : ℝ) • M 0 z'.1) z :=
        scalar.continuous.continuousAt.comp ((hj 0).continuousAt.comp continuousAt_fst)
      have hsum : ContinuousAt (fun z' : Z => ∑ j, fderiv ℝ (M j) z'.1 (z'.2 j)) z :=
        tendsto_finsetSum Finset.univ fun j _ => (hd j).tendsto
      exact (h₀.add hsum).sub continuousAt_const
    exact continuousAt_chart_sum Q Dv base G.remainder N hbase hg' hn
  · intro α R B Δ u z w y hB hsmall hΔ hu hz huz hw hy hwy
    let P := ContinuousLinearMap.fst ℝ X (Fin (n+1) → X)
    have fstBound (f : Point n → Z) := cylHolder_comp_contraction_le P
      (ContinuousLinearMap.norm_fst_le ℝ X (Fin (n+1) → X)) α R f
    obtain ⟨b₁,b₂⟩ := hMb α R B Δ u z hB (hsmall.trans_le hδM) hΔ hu hz huz
    have hn := hN α R B hB (hsmall.trans_le hδN)
    have n₁ := hn.1 (fun p => (u p).1) ((fstBound u).trans hu)
    have n₂ := hn.2 (fun p => (u p).1) (fun p => (z p).1) Δ hΔ
      ((fstBound u).trans hu) ((fstBound z).trans hz) ((fstBound (fun p => u p - z p)).trans huz)
    have g₁ := fluxHolder_comp Dv α R _ (G.size α R B hB (hsmall.trans_le hδG) w hw).2
    have g₂ := fluxHolder_comp Dv α R _ (G.difference α R B Δ hB (hsmall.trans_le hδG)
      hΔ w y hw hy hwy).2
    have hArr := cylHolder_three_remainders α R _ _ _ hcM hcG hcN (sq_nonneg B)
      b₁ (by simpa only [cG,mul_assoc] using g₁) n₁
    have hDiff := cylHolder_three_remainders α R _ _ _ hcM hcG hcN (mul_nonneg hB hΔ)
      (by simpa only [mul_assoc] using b₂)
      (by simpa only [cG,mul_assoc,map_sub] using g₂) (by simpa only [mul_assoc] using n₂)
    have hEq : (fun p => arr (u p) (w p) - arr (z p) (y p)) =
        (fun p => base (u p) - base (z p)) +
        (fun p => Dv (G.remainder (w p)) - Dv (G.remainder (y p))) -
        (fun p => N (u p).1 - N (z p).1) := by
      funext p
      dsimp only [arr,Pi.sub_apply,Pi.add_apply]
      abel
    constructor
    · have h := fluxHolder_comp Q α R (fun p => arr (u p) (w p)) hArr
      simpa only [mul_assoc] using h
    · have h := fluxHolder_comp Q α R (fun p => arr (u p) (w p) - arr (z p) (y p))
          (by rw [hEq]; exact hDiff)
      simpa only [mul_assoc,map_sub] using h
  · intro a b H u w p hnear hsmall hrep hd hdu η hη
    have hat := hnear.self_of_nhds
    rw [hQval]
    apply D.angularDivergenceHighL2CLM_pairing k hs hm _ _ _ η hη
    intro i x hx c
    let J q y := simonTranslationCovariantTrialJet A a b H q (D.index i) y
    let eC := EuclideanSpace.single c (1:ℝ)
    let C (j : Fin (n+1)) (q : Point n) := simonHighBaseCurrentRemainder v hk j (D.index i) x (J q x) eC
    let W := H^{(s:ℝ)}(Vec l)
    let chartProj : (Fin D.count → Fin d → W) →L[ℝ] (Fin d → W) := ContinuousLinearMap.proj i
    let compProj : (Fin d → W) →L[ℝ] W := ContinuousLinearMap.proj c
    let realEval : W →L[ℝ] ℝ :=
      Complex.reCLM.comp ((chartBesselPointEvalL hm (Nat.cast_nonneg s) x).restrictScalars ℝ)
    let ev := realEval.comp (compProj.comp chartProj)
    have hC (j : Fin (n+1)) : ev ∘ (M j ∘ (fun q => (u q).1)) =ᶠ[𝓝 p] C j := by
      filter_upwards [hnear] with q hq
      obtain ⟨hreal,hjet⟩ := hq.2 i x (ball_subset_closedBall hx)
      exact (hMe _ (hq.1.trans_le hδt) i c x (ball_subset_closedBall hx) hreal j).trans
        (congrArg (fun z => simonHighBaseCurrentRemainder v hk j (D.index i) x z eC) hjet)
    have hb : ev (base (u p)) = simonHighBaseDivergenceRemainder v hk a b H p (D.index i) x eC := by
      have hpair : u p = ((u p).1,fun j => p.1 • dirDeriv (coordDir n j) (fun q => (u q).1) p) :=
        Prod.ext rfl (funext hdu)
      exact (congrArg (fun z => ev (base z)) hpair).trans
        (eval_simonScaledEulerFlux_of_eventuallyEq (k-1) M (fun q => (u q).1) hd
          (fun j => ((hM j).1 _ (mem_ball_zero_iff.mpr (hat.1.trans_le hδt))).differentiableAt)
          ev C hC)
    have hg' : ev (Dv (G.remainder (w p))) = simonHighAngularDivergenceRemainder v hk a b H p (D.index i) c x := by
      apply D.angularFluxDivergenceArrayCLM_eval_of_eq_on hm hm' (G.remainder (w p)) i
        (fun j c' y => simonHighAngularFluxRemainder v hk (D.index i) y (J p y) j c') isOpen_ball hx _ c
      intro j c' y hy
      obtain ⟨hreal,hjet⟩ := hrep i y (ball_subset_closedBall hy)
      exact ((G.pointwise _ (hsmall.trans_le hδG) i j c' y (ball_subset_closedBall hy) hreal).2).trans
        (congrArg (fun z => simonHighAngularFluxRemainder v hk (D.index i) y z j c') hjet)
    obtain ⟨hreal,hjet⟩ := hat.2 i x (ball_subset_closedBall hx)
    have hn : ev (N (u p).1) = simonHighHeightValueRemainder v hk (D.index i) x (J p x) eC :=
      (hNe _ (hat.1.trans_le hδN) i c x (ball_subset_closedBall hx) hreal).trans
        (congrArg (fun z => simonHighHeightValueRemainder v hk (D.index i) x z eC) hjet)
    change ev (base (u p) + Dv (G.remainder (w p)) - N (u p).1) = _
    rw [map_sub,map_add,hb,hg',hn]
    rfl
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
    have ha : ev (Dv (G.remainder y)) = ∑ a : Fin l,
        lineDeriv ℝ (fun x' => simonHighAngularFluxRemainder v hk (D.index i) x' (J i x') a c) x
          (EuclideanSpace.single a 1) := by
      apply D.angularFluxDivergenceArrayCLM_eval_of_eq_on hm hm' (G.remainder y) i
        (fun a c' x' => simonHighAngularFluxRemainder v hk (D.index i) x' (J i x') a c') isOpen_ball hx _ c
      intro a c' x' hx'
      obtain ⟨hr,hj⟩ := hw i x' (ball_subset_closedBall hx')
      exact ((G.pointwise _ (hy.trans_le hδG) i a c' x' (ball_subset_closedBall hx') hr).2).trans
        (congrArg (fun j => simonHighAngularFluxRemainder v hk (D.index i) x' j a c') hj)
    have hn : ev (N z.1) = simonHighHeightValueRemainder v hk (D.index i) x (J i x) eC :=
      (hNe _ (hz.trans_le hδN) i c x hx' (hu i x hx').1).trans
        (congrArg (fun j => simonHighHeightValueRemainder v hk (D.index i) x j eC) (hu i x hx').2)
    change ev (base z + Dv (G.remainder y) - N z.1) = _
    rw [map_sub,map_add,hb,ha,hn]
    rfl

/-- The signed high chart remainder has radius-uniform quadratic and difference
bounds on chart inputs. If the two jet arrays represent the physical first jet
and the base array represents its weighted derivative, the lift has the exact
signed pairing against every smooth high test. -/
theorem HasSimonGaugeModelGeometry.exists_highSobolevTaylor_of_chartInputs
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hv : v 0 = 0) (hk : k = l+1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (hm : finrank ℝ (Vec l) < 2*(s : ℝ)) {ι : Type*} [Fintype ι]
    (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) :
    let X := SimonFluxChartInputs D ι s
    let Y := SimonFluxChartInputs D ι (s+1)
    let Z := X × (Fin (n+1) → X)
    let hm' : finrank ℝ (Vec l) < 2*((s+1 : ℕ) : ℝ) := by push_cast; linarith only [hm]
    ∃ V : Z → Y → LinkSobolev A s, ∃ C ≥ (0:ℝ), ∃ δ > (0:ℝ),
      (∀ z y, is_high_link_section A k (V z y)) ∧
      (∀ z y, ‖z.1‖ < δ → ‖y‖ < δ → ContinuousAt (fun zy : Z × Y => V zy.1 zy.2) (z,y)) ∧
      (∀ (α : ℝ≥0) (R B Δ : ℝ) (u z : Point n → Z) (w y : Point n → Y),
        0 ≤ B → B < δ → 0 ≤ Δ →
        cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R z ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => u p - z p) ≤ ENNReal.ofReal Δ →
        cylHolder α R w ≤ ENNReal.ofReal B → cylHolder α R y ≤ ENNReal.ofReal B →
        cylHolder α R (fun p => w p - y p) ≤ ENNReal.ofReal Δ →
        cylHolder α R (fun p => V (u p) (w p)) ≤ ENNReal.ofReal (C*B^2) ∧
        cylHolder α R (fun p => V (u p) (w p) - V (z p) (y p)) ≤ ENNReal.ofReal (C*B*Δ)) ∧
      ∀ (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
        (H : Point n → C(Γ,Vec d)) (u : Point n → Z) (w : Point n → Y) (p : Point n),
        (∀ᶠ q in 𝓝 p, ‖(u q).1‖ < δ ∧ RepresentsTranslationJet D hm e (u q).1
          (fun i x => simonTranslationCovariantTrialJet A a b H q (D.index i) x)) →
        ‖w p‖ < δ → RepresentsTranslationJet D hm' e (w p)
          (fun i x => simonTranslationCovariantTrialJet A a b H p (D.index i) x) →
        DifferentiableAt ℝ (fun q => (u q).1) p →
        (∀ j, (u p).2 j = p.1 • dirDeriv (coordDir n j) (fun q => (u q).1) p) →
        ∀ η : SmoothNormalSection A,
          is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
          letI := A.chartedSpace
          ⟪lowerLinkJet A (Nat.zero_le s) (V (u p) (w p)), (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
            -(∑ i, ∫ x in ball (D.center i) (D.radius i),
              D.angularAdjointPartition i (A.param (D.index i) x) *
                ⟪simonHighCombinedChartRemainder v hk a b H p (D.index i) x,
                  (η.val (A.param (D.index i) x)).val⟫_ℝ) := by
  obtain ⟨V,C,hC,r,hr,hHigh,hcont,hbound,hpair,_⟩ :=
    hg.exists_highSobolevTaylor_with_affinePairing chart D hv hk hmin hint hm e
  exact ⟨V,C,hC,r,hr,hHigh,hcont,hbound,hpair⟩

end
end Schauder.Analyticity
