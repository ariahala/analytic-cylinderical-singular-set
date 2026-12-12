import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySimonChartIdentification
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyBoundedNormalProjection
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonTiltedLabelRecovery

/-! # Analytic first angular jets of the raw horizontal cylinder trace -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff NNReal Topology

noncomputable section

open private boundedBilinear from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyBoundedNormalProjection

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 90000 in
set_option cleanup.letToHave false in
private theorem NormalizedLinkChart.exists_open_horizontalLinkTrace_base_jets
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k) :
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ O : Set B, IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧ ∀ j : Fin C.count,
      let X := C.curvatureChartCore j
      let c := A.param (C.index j)
      ∃ (P : B → X →ᵇ Vec d) (P' : Fin l → B → X →ᵇ Vec d)
        (N : B → X →ᵇ (Vec d →L[ℝ] Vec d)) (N' : Fin l → B → X →ᵇ (Vec d →L[ℝ] Vec d)),
        AnalyticOnNhd ℝ P O ∧ (∀ i, AnalyticOnNhd ℝ (P' i) O) ∧
        AnalyticOnNhd ℝ N O ∧ (∀ i, AnalyticOnNhd ℝ (N' i) O) ∧
        ∀ b : chart.domain, b.val ∈ O → ∀ q : X,
          let p := fun z => linkDirection (chart.height b).val (c z)
          let M := fun z => linkPolarNormalTransportAt (chart.height b).val (c z)
          P b.val q = p q ∧ (∀ i, P' i b.val q = chartPartial i p q) ∧
          N b.val q = M q ∧ (∀ i, N' i b.val q = chartPartial i M q) ∧
          DifferentiableAt ℝ p q.val ∧ DifferentiableAt ℝ M q.val := by
  let α : ℝ≥0 := 1 / 2
  have hα : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  obtain ⟨V, ρ, K, η, _, hη, _, _, hFamily, hK, _, hExhaust, _, hPosition, hJoint, _, _, hNormal⟩ :=
    exists_analytic_minimalLinkFamily C hs hk hmin hα hα₁ hint
  let B := ↥(linkDegreeOneSubspace A k)
  let U : Set B := ball 0 ρ
  let v (b : B) := holderHeightSection C (V b)
  obtain ⟨O, hO, hO₀, hdom, hOU, hmatch⟩ := chart.exists_open_height_eq_of_exhaustion v
    (fun b hb => (hFamily b hb).2.2.1) K hK hη hExhaust
  refine ⟨O, hO, hO₀, hdom, ?_⟩
  intro j
  let X := C.curvatureChartCore j
  let Ω := C.heightChartOpens j
  let c := A.param (C.index j)
  let F := Vec d →L[ℝ] Vec d
  let _ : NormedAddCommGroup F := ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ F := by
    dsimp only [F]
    infer_instance
  let _ (r : ℕ) : NormedAddCommGroup
      (ContinuousMultilinearMap ℝ (fun _ : Fin r => Vec l) F) :=
    ContinuousMultilinearMap.normedAddCommGroup'
  let _ (r : ℕ) : NormedSpace ℝ
      (ContinuousMultilinearMap ℝ (fun _ : Fin r => Vec l) F) :=
    ContinuousMultilinearMap.normedSpace'
  have hXΩ : X ⊆ (Ω : Set (Vec l)) :=
    closedBall_subset_ball (by linarith only [(C.good j).1])
  have hXSrc : X ⊆ c.source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  let incl : C(X, Ω) := ⟨fun q => ⟨q.val, hXΩ q.property⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨H, hH, hHrep⟩ := hPosition 0 j
  let R := BoundedContinuousFunction.compContinuousCLM (Vec d) ℝ incl
  let L₀ := R.comp (CkHolderSpaceOn.toBoundedContinuousFunctionCLM
    (k := 2) (α := α) (Ω := Ω) (F := Vec d))
  let L₁ (i : Fin l) := R.comp (((ContinuousLinearMap.apply ℝ (Vec d)
    (EuclideanSpace.single i 1)).compLeftContinuousBounded Ω).comp
      ((CkHolderSpaceOn.toBoundedContinuousFunctionCLM (k := 1) (α := α) (Ω := Ω)
        (F := Vec l →L[ℝ] Vec d)).comp chartFDerivL))
  obtain ⟨J, hJ, hJrep⟩ := hNormal j 1
  let Z (m : Fin 2) := ContinuousMultilinearMap ℝ (fun _ : Fin m.val => Vec l) F
  let W (m : Fin 2) (b : B) : X →ᵇ Z m := HolderSpace.toBoundedContinuousFunctionCLM (J b m)
  have hW (m : Fin 2) : AnalyticOnNhd ℝ (W m) O := by
    intro b hb
    let D : (∀ a : Fin 2, HolderSpace α X (Z a)) →L[ℝ] X →ᵇ Z m :=
      HolderSpace.toBoundedContinuousFunctionCLM.comp (ContinuousLinearMap.proj (R := ℝ) m)
    exact (D.analyticAt (J b)).comp (hJ b (hOU hb))
  let D₀ := ((continuousMultilinearCurryFin0 ℝ (Vec l) F).toContinuousLinearMap).compLeftContinuousBounded X
  let D₁ (i : Fin l) := ((ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i 1)).comp
    (continuousMultilinearCurryFin1 ℝ (Vec l) F).toContinuousLinearMap).compLeftContinuousBounded X
  refine ⟨fun b => L₀ (H b), fun i b => L₁ i (H b), fun b => D₀ (W 0 b),
    fun i b => D₁ i (W 1 b), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun b hb => (L₀.analyticAt _).comp (hH b (hOU hb))
  · exact fun i b hb => ((L₁ i).analyticAt _).comp (hH b (hOU hb))
  · exact fun b hb => (D₀.analyticAt _).comp (hW 0 b hb)
  · exact fun i b hb => ((D₁ i).analyticAt _).comp (hW 1 b hb)
  · intro b hb q
    have hheight := hmatch b hb
    dsimp only
    rw [hheight]
    have hu : b.val ∈ U := hOU hb
    let p (z : Vec l) := linkDirection (v b.val) (c z)
    let M (z : Vec l) := linkPolarNormalTransportAt (v b.val) (c z)
    have hslice {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : B × Vec l → Y)
        (hf : ContDiffOn ℝ ∞ f (U ×ˢ c.source)) :
        DifferentiableAt ℝ (fun z => f (b.val, z)) q.val :=
      ((hf.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hz => ⟨hu, hz⟩)).contDiffAt
        (c.open_source.mem_nhds (hXSrc q.property))).differentiableAt (by simp)
    refine ⟨hHrep b.val hu (incl q), ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      change chartFDerivL (H b.val) (incl q) (EuclideanSpace.single i 1) =
        fderiv ℝ p q (EuclideanSpace.single i 1)
      have hrep (u : Ω) : p u = H b.val u := (hHrep b.val hu u).symm
      rw [chartFDerivL_apply_of_rep (H b.val) (f := p) hrep (incl q)]
      rfl
    · change continuousMultilinearCurryFin0 ℝ (Vec l) F (J b.val 0 q) = M q
      rw [hJrep ⟨b.val, hu⟩ q 0, continuousMultilinearCurryFin0_apply]
      change iteratedFDeriv ℝ 0 M q.val 0 = M q
      rfl
    · intro i
      change (continuousMultilinearCurryFin1 ℝ (Vec l) F (J b.val 1 q))
        (EuclideanSpace.single i 1) = chartPartial i M q
      rw [hJrep ⟨b.val, hu⟩ q 1, continuousMultilinearCurryFin1_apply]
      change iteratedFDeriv ℝ 1 M q.val (Fin.snoc 0 (EuclideanSpace.single i 1)) = chartPartial i M q
      simp only [iteratedFDeriv_one_apply, Fin.snoc_zero, chartPartial]
    · exact hslice (fun z => linkDirection (v z.1) (c z.2)) (hJoint (C.index j)).1
    · exact hslice (fun z => linkPolarNormalTransportAt (v z.1) (c z.2)) (hJoint (C.index j)).2

set_option maxHeartbeats 1600000 in
set_option cleanup.letToHave false in
/-- Analytic translation and slice-label traces, together with analytic first
angular jets of the high-mode trace, give analytic first angular jets of the
raw horizontal trace. The slice-label neighborhood is chosen before the traces. -/
theorem NormalizedLinkChart.exists_open_analytic_horizontalLinkTrace_jets
    (chart : NormalizedLinkChart A k) (C : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k) :
    ∃ O : Set ↥(linkDegreeOneSubspace A k), IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧
      ∀ (n : ℕ) (S : Set (Vec n)) (a : Vec n → Vec d) (β : Vec n → chart.domain) (χ : Vec n → Γ → Vec d),
        AnalyticOnNhd ℝ a S → AnalyticOnNhd ℝ (fun y => (β y).val) S →
        (∀ y ∈ S, (β y).val ∈ O) →
        ∀ (W : ∀ j, Vec n → C.curvatureChartCore j →ᵇ Vec d)
          (D : ∀ j, Fin l → Vec n → C.curvatureChartCore j →ᵇ Vec d),
          (∀ j, AnalyticOnNhd ℝ (W j) S) → (∀ j i, AnalyticOnNhd ℝ (D j i) S) →
          (∀ y ∈ S, ∀ j (q : C.curvatureChartCore j),
            let u := fun p => χ y (A.param (C.index j) p)
            W j y q = u q ∧ (∀ i, D j i y q = chartPartial i u q) ∧ DifferentiableAt ℝ u q.val) →
          ∃ (Y : ∀ j, Vec n → C.curvatureChartCore j →ᵇ Vec d)
            (T : ∀ j, Fin l → Vec n → C.curvatureChartCore j →ᵇ Vec d),
            (∀ j, AnalyticOnNhd ℝ (Y j) S) ∧ (∀ j i, AnalyticOnNhd ℝ (T j i) S) ∧
            ∀ y ∈ S, ∀ j (q : C.curvatureChartCore j),
              let f := fun p => horizontalLinkTrace chart (a y) (β y) (χ y) (A.param (C.index j) p)
              Y j y q = f q ∧ (∀ i, T j i y q = chartPartial i f q) ∧ DifferentiableAt ℝ f q.val := by
  obtain ⟨O, hO, hO₀, hdom, h⟩ := chart.exists_open_horizontalLinkTrace_base_jets C hs hk hmin hint
  choose P P' N N' hP hP' hN hN' hrep using h
  refine ⟨O, hO, hO₀, hdom, ?_⟩
  intro n S a β χ ha hβ hb W D hW hD hχ
  let _ (j : Fin C.count) : CompactSpace (C.curvatureChartCore j) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K (j : Fin C.count) := C.curvatureChartCore j
  let E (j : Fin C.count) := boundedBilinear (X := K j)
    (ContinuousLinearMap.apply ℝ (Vec d) (E' := Vec d))
  let L (j : Fin C.count) : Vec d →L[ℝ] K j →ᵇ Vec d :=
    HolderSpace.toBoundedContinuousFunctionCLM.comp (HolderSpace.constL (α := 0))
  let Y (j : Fin C.count) (y : Vec n) :=
    L j (a y) + P j (β y).val + E j (W j y) (N j (β y).val)
  let T (j : Fin C.count) (i : Fin l) (y : Vec n) :=
    P' j i (β y).val + E j (D j i y) (N j (β y).val) + E j (W j y) (N' j i (β y).val)
  let β' (y : Vec n) : ↥(linkDegreeOneSubspace A k) := (β y).val
  have hPβ (j) : AnalyticOnNhd ℝ (P j ∘ β') S := (hP j).comp hβ hb
  have hP'β (j i) : AnalyticOnNhd ℝ (P' j i ∘ β') S := (hP' j i).comp hβ hb
  have hNβ (j) : AnalyticOnNhd ℝ (N j ∘ β') S := (hN j).comp hβ hb
  have hN'β (j i) : AnalyticOnNhd ℝ (N' j i ∘ β') S := (hN' j i).comp hβ hb
  refine ⟨Y, T, ?_, ?_, ?_⟩
  · intro j y hy
    have hY₀ := ((L j).analyticAt _).comp (ha y hy)
    exact (hY₀.add (hPβ j y hy)).add
      (((E j).analyticAt_bilinear _).comp₂ (hW j y hy) (hNβ j y hy))
  · intro j i y hy
    have hfirst := ((E j).analyticAt_bilinear _).comp₂ (hD j i y hy) (hNβ j y hy)
    have hsecond := ((E j).analyticAt_bilinear _).comp₂ (hW j y hy) (hN'β j i y hy)
    exact ((hP'β j i y hy).add hfirst).add hsecond
  · intro y hy j q
    obtain ⟨hPv, hPd, hNv, hNd, hPos, hNormal⟩ := hrep j (β y) (hb y hy) q
    obtain ⟨huv, hud, hu⟩ := hχ y hy j q
    let p (z : Vec l) := linkDirection (chart.height (β y)).val (A.param (C.index j) z)
    let M (z : Vec l) := linkPolarNormalTransportAt (chart.height (β y)).val (A.param (C.index j) z)
    let u (z : Vec l) := χ y (A.param (C.index j) z)
    let f (z : Vec l) := horizontalLinkTrace chart (a y) (β y) (χ y) (A.param (C.index j) z)
    have hF : HasFDerivAt f (fderiv ℝ p q + (M q).comp (fderiv ℝ u q) +
        (fderiv ℝ M q).flip (u q)) q.val := by
      have hf := (hPos.hasFDerivAt.const_add (a y)).add (hNormal.hasFDerivAt.clm_apply hu.hasFDerivAt)
      rw [← add_assoc] at hf
      exact hf
    refine ⟨?_, ?_, hF.differentiableAt⟩
    · change a y + P j (β y).val q + N j (β y).val q (W j y q) = f q
      rw [hPv, hNv, huv]
      rfl
    · intro i
      change P' j i (β y).val q + N j (β y).val q (D j i y q) +
        N' j i (β y).val q (W j y q) = chartPartial i f q
      rw [hPd, hNv, hud, hNd, huv]
      change fderiv ℝ p q (EuclideanSpace.single i 1) +
        M q (fderiv ℝ u q (EuclideanSpace.single i 1)) +
        fderiv ℝ M q (EuclideanSpace.single i 1) (u q) = fderiv ℝ f q (EuclideanSpace.single i 1)
      rw [hF.fderiv]
      rfl

end

end Schauder.Analyticity
