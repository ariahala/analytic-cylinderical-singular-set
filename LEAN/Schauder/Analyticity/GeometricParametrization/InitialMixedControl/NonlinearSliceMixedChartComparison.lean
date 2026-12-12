import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceSolvedAngularChartJets
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonChartReconstruction

/-! # Mixed radius, spine and angle derivatives at the two normalized gauges -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

/-- On every closed angular core the physical endpoint normals are jointly smooth, and
every mixed derivative of their difference is small throughout the normalized base. -/
def UnitSliceMixedChartJetComparison {A : LinkAtlas l Γ} (C : AnnularChartCover A)
    (v₀ v₁ : Point n → C(Γ, Vec d)) (K : ℕ → ℝ) (a : ℝ) : Prop :=
  ∀ e ∈ unitAnnulusNormalizedBase n, ∀ j p, p ∈ closedBall (C.center j) (C.radius j) →
    let v (f : Point n → C(Γ, Vec d)) (w : Point n × Vec l) := f w.1 (A.param (C.index j) w.2)
    ContDiffAt ℝ ∞ (v v₀) (e,p) ∧ ContDiffAt ℝ ∞ (v v₁) (e,p) ∧
    ∀ m, ‖iteratedFDeriv ℝ m (v v₁ - v v₀) (e,p)‖ ≤ K m * a

open private affine_restriction_jet from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonAtlas

omit [CompactSpace Γ] in
/-- Fixing a base point restricts every argument of the full derivative to angular
directions, preserving its operator norm bound. -/
theorem UnitSliceMixedChartJetComparison.angularAt {A : LinkAtlas l Γ} {C : AnnularChartCover A}
    {v₀ v₁ : Point n → C(Γ,Vec d)} {K : ℕ → ℝ} {a : ℝ}
    (h : UnitSliceMixedChartJetComparison C v₀ v₁ K a) (e : Point n)
    (he : e ∈ unitAnnulusNormalizedBase n) : UnitSliceAngularJetComparison C (v₀ e) (v₁ e) K a := by
  intro j p hp
  obtain ⟨hs₀,hs₁,hJ⟩ := h e he j p hp
  refine ⟨hs₀.comp p (contDiffAt_const.prodMk contDiffAt_id),
    hs₁.comp p (contDiffAt_const.prodMk contDiffAt_id), fun m => ?_⟩
  let f (w : Point n × Vec l) := v₁ w.1 (A.param (C.index j) w.2) - v₀ w.1 (A.param (C.index j) w.2)
  let L := ContinuousLinearMap.inr ℝ (Point n) (Vec l)
  have hw (q : Vec l) : (e,0) + L q = (e,q) := by simp [L]
  have hd : ContDiffAt ℝ ∞ f ((e,0) + L p) := (hw p).symm ▸ hs₁.sub hs₀
  have ht := affine_restriction_jet L f (e,0) p m hd
  simp only [hw] at ht
  change ‖iteratedFDeriv ℝ m (fun q => f (e,q)) p‖ ≤ _
  rw [ht]
  apply ((iteratedFDeriv ℝ m f (e,p)).norm_compContinuousLinearMap_le (fun _ => L)).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans (hJ m)
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_inr_le_one ℝ (Point n) (Vec l)) (n := m)

private theorem zeroExponentBound {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {S : Set E} {f : E → Y} {m : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ≤ m, ∀ w ∈ S, ‖iteratedFDeriv ℝ i f w‖ ≤ B) :
    HorizontalHolderBound S f m 0 (2 * B) := by
  refine ⟨fun i hi w hw => (h i hi w hw).trans (by linarith), fun p hp q hq => ?_⟩
  rw [Real.rpow_zero, mul_one, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h m le_rfl p hp) (h m le_rfl q hq))

private def jetSum (M : ℕ → ℝ) (m : ℕ) := ∑ i ∈ Finset.range (m+1), M i

private theorem le_jetSum {M : ℕ → ℝ} (hM : ∀ i, 0 ≤ M i) {i m : ℕ} (hi : i ≤ m) :
    M i ≤ jetSum M m :=
  Finset.single_le_sum (fun j _ => hM j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 1800000 in
/-- Substituting the solved gauges into the two endpoint charts controls the full mixed
jet on the normalized annulus. The constants are chosen before either height or gauge. -/
theorem exists_unitSliceMixedChartJetComparison
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    {C : AnnularChartCover A} {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) (Cg M : ℕ → ℝ)
    (hCg : ∀ m, 0 ≤ Cg m) (hM : ∀ m, 0 ≤ M m) :
    ∃ K : ℕ → ℝ, (∀ m, 0 ≤ K m) ∧
    ∀ {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ} {Ch : ℕ → ℝ} {R : ℝ}
      {g₀ g₁ : Point n → Vec d × ↥(linkDegreeOneSubspace A k)} {v₀ v₁ : Point n → C(Γ,Vec d)}
      (F : UnitAnnulusGaugeEndpointFields P h₀ h₁ a),
      0 ≤ a → R ≤ P.threshold/2 →
      IsNormalizedAngularSlicePair A hsphere k Θ T h₀ h₁ a Cg Ch R g₀ g₁ v₀ v₁ →
      (∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ P.threshold ∧
        UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ P.threshold) →
      P.Realizes h₀ h₁ a →
      (∀ e ∈ unitAnnulusNormalizedBase n, ∀ j p, p ∈ closedBall (C.center j) (C.radius j) →
        ∀ t : Vec d × ↥(linkDegreeOneSubspace A k), ‖t‖ ≤ P.threshold/2 → ∀ m,
        ‖iteratedFDeriv ℝ m (unitAnnulusRootNormalChart A (C.index j) F.root 0)
          (t.1,(t.2,p),e)‖ ≤ M m) →
      (∀ e ∈ unitAnnulusNormalizedBase n, ∀ θ : Γ,
        v₀ e θ = (F.root 0 (g₀ e).1 (g₀ e).2 (e.1,θ,e.2)).2.2 ∧
        v₁ e θ = (F.root 1 (g₁ e).1 (g₁ e).2 (e.1,θ,e.2)).2.2) →
      UnitSliceMixedChartJetComparison C v₀ v₁ K a := by
  classical
  let B := ↥(linkDegreeOneSubspace A k)
  let X := Vec d × B
  let V := unitAnnulusNormalizedBase n
  have hV : IsOpen V := isOpen_Ioo.prod isOpen_ball
  have hVc : Convex ℝ V := (convex_Ioo ..).prod (convex_ball ..)
  let π := unitAnnulusGaugeChartPermutation (B := B) (d := d) (l := l) (n := n)
  choose K hK hrec using fun m : ℕ =>
    exists_gaugeReconstruction_chart_holderBound (E := Point n) (P := Vec l) (X := X) (Y := Vec d)
      m (2 * jetSum M (m+1)) (max 1 (Cg m)) (2 * jetSum P.bound m) (Cg m)
      (mul_nonneg (by norm_num) ((hM 0).trans (le_jetSum hM (Nat.zero_le _))))
      (le_max_left ..)
      (mul_nonneg (by norm_num) ((P.bound_nonneg 0).trans (le_jetSum P.bound_nonneg (Nat.zero_le _))))
      (hCg m)
  refine ⟨K, hK, ?_⟩
  intro h₀ h₁ a Ch R g₀ g₁ v₀ v₁ F ha hR hpair hsmall hreal hOrd hroot e he j
  let D := closedBall (C.center j) (C.radius j)
  let S := V ×ˢ ball (C.center j) (C.radius j)
  let U := (V ×ˢ D) ×ˢ closedBall (0 : X) (P.threshold/2)
  let f (s : ℝ) := unitAnnulusRootNormalChart A (C.index j) F.root s
  let d₀ := f 0 ∘ π
  let d₁ := f 1 ∘ π
  let v (h : Point n → C(Γ,Vec d)) (w : Point n × Vec l) := h w.1 (A.param (C.index j) w.2)
  have hU : Convex ℝ U := (hVc.prod (convex_closedBall ..)).prod (convex_closedBall ..)
  have htrial (x : Point n) (hx : x ∈ V) :
      g₀ x ∈ closedBall (0 : X) (P.threshold/2) ∧ g₁ x ∈ closedBall (0 : X) (P.threshold/2) := by
    obtain ⟨ht₀,ht₁,_⟩ := hpair.2.2.2.2.1 x hx
    exact ⟨closedBall_subset_closedBall hR (ball_subset_closedBall ht₀),
      closedBall_subset_closedBall hR (ball_subset_closedBall ht₁)⟩
  have hjets (w : (Point n × Vec l) × X) (hw : w ∈ U) := by
    have ht := (mem_closedBall_zero_iff.mp hw.2).trans_lt (half_lt_self P.threshold_pos)
    have hbase : w.1.1.1 ∈ Ioo (3/4:ℝ) (3/2) ∧ w.1.1.2 ∈ ball 0 (1/2) := hw.1.1
    exact hreal.chartJets F hsmall j (π w) ((norm_fst_le w.2).trans_lt ht)
      ((norm_snd_le w.2).trans_lt ht) hw.1.2
      ⟨lt_trans (by norm_num) hbase.1.1, lt_trans hbase.1.2 (by norm_num)⟩
      (ball_subset_ball (by norm_num) hbase.2)
  have hs₀ (w) (hw : w ∈ U) : ContDiffAt ℝ ∞ d₀ w :=
    ((hjets w hw).1 0 (by constructor <;> norm_num)).comp w π.contDiff.contDiffAt
  have hs₁ (w) (hw : w ∈ U) : ContDiffAt ℝ ∞ d₁ w :=
    ((hjets w hw).1 1 (by constructor <;> norm_num)).comp w π.contDiff.contDiffAt
  have heq (w : Point n × Vec l) (hw : w.1 ∈ V) :
      v v₀ =ᶠ[𝓝 w] (fun z => d₀ (z,g₀ z.1)) ∧ v v₁ =ᶠ[𝓝 w] (fun z => d₁ (z,g₁ z.1)) := by
    have hpre : ∀ᶠ z : Point n × Vec l in 𝓝 w, z.1 ∈ V :=
      (hV.preimage continuous_fst).mem_nhds hw
    exact ⟨hpre.mono (fun z hz => (hroot z.1 hz (A.param (C.index j) z.2)).1),
      hpre.mono (fun z hz => (hroot z.1 hz (A.param (C.index j) z.2)).2)⟩
  have hsol (w : Point n × Vec l) (hw : w.1 ∈ V) (hq : w.2 ∈ D) :
      ContDiffAt ℝ ∞ (v v₀) w ∧ ContDiffAt ℝ ∞ (v v₁) w := by
    have h₀ := (hs₀ (w,g₀ w.1) ⟨⟨hw,hq⟩,(htrial _ hw).1⟩).comp w
      (contDiffAt_id.prodMk ((hpair.1.contDiffAt (hV.mem_nhds hw)).comp w contDiffAt_fst))
    have h₁ := (hs₁ (w,g₁ w.1) ⟨⟨hw,hq⟩,(htrial _ hw).2⟩).comp w
      (contDiffAt_id.prodMk ((hpair.2.1.contDiffAt (hV.mem_nhds hw)).comp w contDiffAt_fst))
    exact ⟨h₀.congr_of_eventuallyEq (heq w hw).1, h₁.congr_of_eventuallyEq (heq w hw).2⟩
  intro p hp
  obtain ⟨hv₀,hv₁⟩ := hsol (e,p) he hp
  refine ⟨hv₀,hv₁,?_⟩
  intro m
  have hg := hpair.2.2.2.2.2 m 0 le_rfl zero_le_one
  have href : HorizontalHolderBound U d₀ (m+1) 0 (2 * jetSum M (m+1)) := by
    apply zeroExponentBound ((hM 0).trans (le_jetSum hM (Nat.zero_le _)))
    intro i hi w hw
    rw [show d₀ = f 0 ∘ π from rfl, π.norm_iteratedFDeriv_comp_right]
    exact (hOrd _ hw.1.1 j _ hw.1.2 _ (mem_closedBall_zero_iff.mp hw.2) i).trans (le_jetSum hM hi)
  have hδ : HorizontalHolderBound U (d₁-d₀) m 0 ((2 * jetSum P.bound m) * a) := by
    rw [mul_assoc]
    apply zeroExponentBound (mul_nonneg ((P.bound_nonneg 0).trans (le_jetSum P.bound_nonneg (Nat.zero_le _))) ha)
    intro i hi w hw
    change ‖iteratedFDeriv ℝ i ((f 1 - f 0) ∘ π) w‖ ≤ _
    rw [π.norm_iteratedFDeriv_comp_right]
    exact ((hjets w hw).2 i).trans (mul_le_mul_of_nonneg_right (le_jetSum P.bound_nonneg hi) ha)
  have hbound := hrec m (S := S) (V := V) (U := U) (d₀ := d₀) (d₁ := d₁) (g₀ := g₀) (g₁ := g₁)
    (hV.prod isOpen_ball) (hVc.prod (convex_ball ..)) hU (fun _ hw => hw.1)
    (fun _ hw => ⟨⟨hw.1,ball_subset_closedBall hw.2⟩,(htrial _ hw.1).1⟩)
    (fun _ hw => ⟨⟨hw.1,ball_subset_closedBall hw.2⟩,(htrial _ hw.1).2⟩)
    le_rfl zero_le_one ha
    (fun w hw => (hs₀ w hw).of_le (by simp))
    (fun w hw => ((hs₁ w hw).sub (hs₀ w hw)).of_le (by simp))
    (fun w hw => (hpair.1.contDiffAt (hV.mem_nhds hw)).of_le (by simp))
    (fun w hw => (hpair.2.1.contDiffAt (hV.mem_nhds hw)).of_le (by simp))
    (fun i hi hi' w hw => ((hg.2.2 w hw i hi hi').1).trans (le_max_right ..))
    (fun i hi hi' w hw => ((hg.2.2 w hw i hi hi').2).trans (le_max_right ..)) href hδ hg.1
  have hclosure : p ∈ closure (ball (C.center j) (C.radius j)) := by
    rwa [closure_ball _ (C.good j).1.ne']
  obtain ⟨q,hq,hlim⟩ := mem_closure_iff_seq_limit.mp hclosure
  have ht := ((hv₁.sub hv₀).continuousAt_iteratedFDeriv (k := m) (by simp)).norm.tendsto.comp
    (tendsto_const_nhds.prodMk_nhds hlim)
  apply le_of_tendsto ht
  apply Eventually.of_forall
  intro i
  have hag := ((heq (e,q i) he).2.sub (heq (e,q i) he).1).iteratedFDeriv ℝ m
  change ‖iteratedFDeriv ℝ m (v v₁ - v v₀) (e,q i)‖ ≤ _
  rw [hag.eq_of_nhds]
  exact hbound.1 m le_rfl (e,q i) ⟨he,hq i⟩

open private norm_applyJet_le from Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionJets

omit [CompactSpace Γ] in
/-- Dividing the signed difference by the radius preserves its full mixed estimates on
the normalized annulus, whose radius stays between three quarters and three halves. -/
theorem exists_unitSliceMixedChartJetComparison_divRadius {A : LinkAtlas l Γ}
    (C : AnnularChartCover A) (K : ℕ → ℝ) (hK : ∀ m, 0 ≤ K m) :
    ∃ D : ℕ → ℝ, (∀ m, 0 ≤ D m) ∧ ∀ {a : ℝ} {v₀ v₁ : Point n → C(Γ,Vec d)},
      0 ≤ a → UnitSliceMixedChartJetComparison C v₀ v₁ K a →
      ∀ e ∈ unitAnnulusNormalizedBase n, ∀ j p, p ∈ closedBall (C.center j) (C.radius j) →
      let w := fun z : Point n × Vec l => z.1.1⁻¹ •
        (v₁ z.1 (A.param (C.index j) z.2) - v₀ z.1 (A.param (C.index j) z.2))
      ContDiffAt ℝ ∞ w (e,p) ∧ ∀ m, ‖iteratedFDeriv ℝ m w (e,p)‖ ≤ D m * a := by
  let T (r : ℝ) : Vec d →L[ℝ] Vec d := r⁻¹ • ContinuousLinearMap.id ℝ (Vec d)
  let J := Icc (3/4:ℝ) (3/2)
  have hT (r : ℝ) (hr : 0 < r) : ContDiffAt ℝ ∞ T r :=
    (contDiffAt_id.inv hr.ne').smul contDiffAt_const
  have hJ (r : ℝ) (hr : r ∈ J) := hT r (lt_of_lt_of_le (by norm_num) hr.1)
  choose B hBJ using fun j : ℕ => isCompact_Icc.exists_bound_of_continuousOn
    (s := J) (f := iteratedFDeriv ℝ j T)
    (fun r hr => ((hJ r hr).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
  have hB (j : ℕ) : 0 ≤ B j :=
    (norm_nonneg _).trans (hBJ j 1 ⟨by norm_num,by norm_num⟩)
  have hBs (m : ℕ) := (hB 0).trans (le_jetSum hB (Nat.zero_le m))
  let P := (ContinuousLinearMap.fst ℝ ℝ (Vec n)).comp (ContinuousLinearMap.fst ℝ (Point n) (Vec l))
  have hP : ‖P‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le ..).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
      (ContinuousLinearMap.norm_fst_le ..))
  let D (m : ℕ) := 2 ^ m * jetSum B m * jetSum K m
  have hKs (m : ℕ) := (hK 0).trans (le_jetSum hK (Nat.zero_le m))
  refine ⟨D, fun m => mul_nonneg (mul_nonneg (by positivity) (hBs m)) (hKs m), ?_⟩
  intro a v₀ v₁ ha hv e he j p hp
  have hJ : e.1 ∈ J := ⟨he.1.1.le, he.1.2.le⟩
  have hT' := hT e.1 (lt_of_lt_of_le (by norm_num) hJ.1)
  have hs : ContDiffAt ℝ ∞ (T ∘ P) (e,p) := hT'.comp (e,p) P.contDiff.contDiffAt
  obtain ⟨hv₀,hv₁,hjets⟩ := hv e he j p hp
  let v (h : Point n → C(Γ,Vec d)) (z : Point n × Vec l) := h z.1 (A.param (C.index j) z.2)
  have hdiff : ContDiffAt ℝ ∞ (v v₁ - v v₀) (e,p) := hv₁.sub hv₀
  refine ⟨hs.clm_apply hdiff, fun m => ?_⟩
  change ‖iteratedFDeriv ℝ m (fun z => (T ∘ P) z ((v v₁ - v v₀) z)) (e,p)‖ ≤ D m * a
  rw [show D m * a = 2 ^ m * jetSum B m * (jetSum K m * a) by dsimp [D]; ring]
  apply norm_applyJet_le le_rfl (hs.of_le (by simp)) (hdiff.of_le (by simp)) (hBs m)
  · intro i hi
    exact (norm_iteratedFDeriv_comp_linear_contraction_le P hP (hT'.of_le (by simp))).trans
      ((hBJ i e.1 hJ).trans (le_jetSum hB hi))
  · intro i hi
    exact (hjets i).trans (mul_le_mul_of_nonneg_right (le_jetSum hK hi) ha)

end Schauder.Analyticity
