import Schauder.Analyticity.Foundations.StandingHypotheses.LinkModel
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # First variation of a translated link cone with a flat spine -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped BigOperators ContDiff

noncomputable section

variable {d n l k : ℕ} {Γ : Set (Vec d)}

private theorem hasCompactSupport_transverseSlice {X : Vec d × Vec n → Vec d × Vec n}
    (hX : HasCompactSupport X) (a : Vec d) (y : Vec n) :
    HasCompactSupport (fun z : Vec d => (X (a + z, y)).1) := by
  have hK : IsCompact ((fun p : Vec d × Vec n => p.1 - a) '' tsupport X) :=
    hX.image (continuous_fst.sub continuous_const)
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro z hz
  refine ⟨(a + z, y), subset_tsupport X ?_, ?_⟩
  · intro h
    exact hz (congrArg Prod.fst h)
  · change a + z - a = z
    abel

private theorem hasCompactSupport_axialSlice {X : Vec d × Vec n → Vec d × Vec n}
    (hX : HasCompactSupport X) (x : Vec d) :
    HasCompactSupport (fun z : Vec n => (X (x, z)).2) := by
  apply HasCompactSupport.of_support_subset_isCompact (hX.image continuous_snd)
  intro z hz
  refine ⟨(x, z), subset_tsupport X ?_, rfl⟩
  intro h
  exact hz (congrArg Prod.snd h)

/-- The axial trace of a variation of the translated cylinder, computed on
the Euclidean spine at fixed transverse coordinate. -/
def linkCylinderAxialDivergence (X : Vec d × Vec n → Vec d × Vec n)
    (x : Vec d) (y : Vec n) : ℝ :=
  ∑ j : Fin n, (fderiv ℝ (fun z : Vec n => (X (x, z)).2) y (EuclideanSpace.single j 1)) j

theorem integral_linkCylinderAxialDivergence_eq_zero
    {X : Vec d × Vec n → Vec d × Vec n} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (x : Vec d) : ∫ y, linkCylinderAxialDivergence X x y = 0 := by
  let g (y : Vec n) := (X (x, y)).2
  have hg : ContDiff ℝ 1 g := (hX.comp (contDiff_prodMk_right x)).snd
  have hgc : HasCompactSupport g := hasCompactSupport_axialSlice hc x
  have hint (j : Fin n) : Integrable fun y => (fderiv ℝ g y (EuclideanSpace.single j 1)) j :=
    ((EuclideanSpace.proj j : Vec n →L[ℝ] ℝ).continuous.comp
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hgc.fderiv_apply ℝ (EuclideanSpace.single j 1)).comp_left rfl)
  unfold linkCylinderAxialDivergence
  rw [integral_finsetSum _ fun j _ => hint j]
  apply Finset.sum_eq_zero
  intro j hj
  let L : Vec n →L[ℝ] ℝ := EuclideanSpace.proj j
  let u := L ∘ g
  have hu : ContDiff ℝ 1 u := L.contDiff.comp hg
  have huc : HasCompactSupport u := hgc.comp_left rfl
  have hD (y : Vec n) : fderiv ℝ u y = L.comp (fderiv ℝ g y) :=
    (L.hasFDerivAt.comp y ((hg.differentiable (by simp) y).hasFDerivAt)).fderiv
  have he (y : Vec n) : fderiv ℝ u y (EuclideanSpace.single j 1) =
      (fderiv ℝ g y (EuclideanSpace.single j 1)) j := by
    rw [hD]
    rfl
  simp_rw [← he]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (μ := (volume : Measure (Vec n))) hu huc (EuclideanSpace.single j 1)

/-- First variation of the translated radial cone times a Euclidean spine,
written as a transverse cone term and an axial term. The order of integration
in each term groups the derivatives in that term. -/
def linkCylinderFirstVariation (A : LinkAtlas l Γ) (a : Vec d)
    (X : Vec d × Vec n → Vec d × Vec n) : ℝ :=
  (∫ y : Vec n, linkConeFirstVariation A (fun x => (X (a + x, y)).1)) +
    ∑ i : Fin A.count,
      ∫ p in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) p).det *
          (∫ r in Ioi (0 : ℝ), r ^ l *
            (∫ y : Vec n, linkCylinderAxialDivergence X (a + r • (A.param i p).val) y))

/-- Cone stationarity and the Euclidean divergence identity give stationarity
of the translated cylinder, with no restriction on the translation. -/
theorem linkCylinderFirstVariation_eq_zero (A : LinkAtlas l Γ) (hA : is_stationary_link_cone A)
    (a : Vec d) {X : Vec d × Vec n → Vec d × Vec n}
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    linkCylinderFirstVariation A a X = 0 := by
  have hTrans (y : Vec n) : linkConeFirstVariation A (fun x => (X (a + x, y)).1) = 0 := by
    have hMap : ContDiff ℝ 1 (fun z : Vec d => (a + z, y)) :=
      (contDiff_const.add contDiff_id).prodMk contDiff_const
    exact hA _ (hX.comp hMap).fst (hasCompactSupport_transverseSlice hc a y)
  simp only [linkCylinderFirstVariation, hTrans, integral_linkCylinderAxialDivergence_eq_zero hX hc,
    mul_zero, integral_zero, Finset.sum_const_zero, add_zero]

/-- Every label in the normalized minimal-link chart gives a stationary
translated cylinder in the split first variation formula. -/
theorem NormalizedLinkChart.exists_linkCylinderFirstVariation_eq_zero
    {A : LinkAtlas l Γ} (chart : NormalizedLinkChart A k) (b : chart.domain) :
    ∃ B : LinkAtlas l (range (linkDirection (chart.height b).val)),
      ∀ a : Vec d, ∀ {X : Vec d × Vec n → Vec d × Vec n},
        ContDiff ℝ 1 X → HasCompactSupport X → linkCylinderFirstVariation B a X = 0 := by
  obtain ⟨B,hB⟩ := (chart.minimal b).2.2
  exact ⟨B, fun a _ hX hc => linkCylinderFirstVariation_eq_zero B hB.2.1 a hX hc⟩

end
end Schauder.Analyticity
