import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartGradientData
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartWeakDifferentiation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2GraphCoefficients

/-! # The weak equation for first derivatives of a C² minimal link graph

The smallness threshold and ellipticity constants are chosen on the reference
chart before the competing graph. Each ambient component of its height then
satisfies a scalar equation with the same principal coefficients.
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped BigOperators

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The threshold and ellipticity constants on a fixed compact chart core also
work on every compact subset where the competing first jet is small. -/
theorem exists_c2MinimalLinkGraph_weak_height_equation_on_compact_subset
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ c Λ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < Λ ∧
      ∀ {S : Set (Vec l)}, IsCompact S → S ⊆ K →
      ∀ (v : NormalSection Γ), isC2MinimalLinkGraph A v →
        let u := fun x => (v (A.param i x)).val
        let a := fun (m n : Fin l) (x : Vec l) => (linkChartMetric (linkNormalGraphChart A v i) x)⁻¹ m n
        let F := c2MinimalLinkGraphChartRHS A v i
        (∀ x ∈ S, ‖u x‖ < δ ∧ ‖fderiv ℝ u x‖ < δ) →
        (∀ x ∈ S, (∀ ξ : Vec l, c * ‖ξ‖ ^ 2 ≤ ∑ m, ∑ n, ξ m * a m n x * ξ n) ∧
          ∀ m n, |a m n x| ≤ Λ) ∧
        (∀ m n, ContDiffOn ℝ 1 (a m n) S) ∧ ContDiffOn ℝ 1 F S ∧
        ∀ (L : Vec d →L[ℝ] ℝ) (k : Fin l),
          let z := fun x => L (u x)
          MemLp (chartDerivativeSource a z k) ⊤ (volume.restrict S) ∧
          ∀ {U : Set (Vec l)}, IsOpen U → U ⊆ S →
            ∀ {φ : Vec l → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
              (∫ x in U, ∑ m, ∑ n, a m n x * chartPartial n (chartPartial k z) x *
                chartPartial m φ x) =
              ∫ x in U, L (F x) * chartPartial k φ x + chartDerivativeSource a z k x * φ x := by
  have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  obtain ⟨δe, hδe, he⟩ := c2MinimalLinkGraph_height_scalar_equation A hmin i hK hsub
  obtain ⟨δg, hδg, hg⟩ := uniform_normalGraph_projection_gap_lt_one A hsphere i hK hsub
  obtain ⟨δa, c, Λ, hδa, hc₀, hΛ, hb⟩ :=
    uniform_normalGraph_inverseMetric_bounds_of_differentiableAt A hsphere i hK hsub
  refine ⟨min δe (min δg δa), c, Λ, lt_min hδe (lt_min hδg hδa), hc₀, hΛ, ?_⟩
  intro S hS hSK v hv u a F hsmall
  have hSsub := hSK.trans hsub
  have hu : ContDiffOn ℝ 2 u (A.param i).source := (hv.2.2 i).1
  have hd (x : Vec l) (hx : x ∈ S) : DifferentiableAt ℝ u x :=
    (hu.contDiffAt ((A.param i).open_source.mem_nhds (hSsub hx))).differentiableAt (by decide)
  have hgap (x : Vec l) (hx : x ∈ S) :=
    hg v x (hSK hx) (hd x hx) ((hsmall x hx).1.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      ((hsmall x hx).2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have ha (m n : Fin l) : ContDiffOn ℝ 1 (a m n) (A.param i).source :=
    fun x hx => (contDiffAt_c2MinimalLinkGraph_inverseMetric A hv hx m n).contDiffWithinAt
  refine ⟨fun x hx => hb v x (hSK hx) (hd x hx)
    ((hsmall x hx).1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    ((hsmall x hx).2.trans_le ((min_le_right _ _).trans (min_le_right _ _))),
    fun m n => (ha m n).mono hSsub, fun x hx =>
      (contDiffAt_c2MinimalLinkGraph_scalarRHS A hmin hv (hSsub hx) (hgap x hx)).contDiffWithinAt, ?_⟩
  intro L k z
  have hz : ContDiffOn ℝ 2 z (A.param i).source :=
    L.contDiff.comp_contDiffOn hu
  have hcont := continuousOn_chartDerivativeSource (A.param i).open_source ha hz k
  refine ⟨(hcont.mono hSsub).memLp_restrict_of_subset_isCompact hS hS.measurableSet
    (Subset.rfl) ⊤, ?_⟩
  intro U hU hUK φ hφ hc hs
  apply integral_chart_differentiated_nondivergence hU (hz.mono (hUK.trans hSsub))
    (fun m n => (ha m n).mono (hUK.trans hSsub)) _ k hφ hc hs
  intro x hx
  have hxK := hUK hx
  have heq : ∑ m : Fin l, ∑ n : Fin l, a m n x • chartPartial m (chartPartial n u) x = F x :=
    he v hv x (hSK hxK) ((hsmall x hxK).1.trans_le (min_le_left _ _))
      ((hsmall x hxK).2.trans_le (min_le_left _ _))
  have hL := congrArg (fun y => L y) heq
  simp only [map_sum, map_smul, smul_eq_mul] at hL
  simpa only [z, chartPartial_chartPartial_comp_linearFunctional (A.param i).open_source
    hu L (hSsub hxK)] using hL

/-- On every open subset of a compact chart core, the derivative of each
component of the height solves the differentiated equation against compactly
supported C¹ tests. The flux datum is C¹ and the scalar source is in L∞.
The bounds on the principal matrix hold on the entire core. -/
theorem exists_c2MinimalLinkGraph_weak_height_equation
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ c Λ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < Λ ∧
      ∀ (v : NormalSection Γ), isC2MinimalLinkGraph A v →
        let u := fun x => (v (A.param i x)).val
        let a := fun (m n : Fin l) (x : Vec l) => (linkChartMetric (linkNormalGraphChart A v i) x)⁻¹ m n
        let F := c2MinimalLinkGraphChartRHS A v i
        (∀ x ∈ K, ‖u x‖ < δ ∧ ‖fderiv ℝ u x‖ < δ) →
        (∀ x ∈ K, (∀ ξ : Vec l, c * ‖ξ‖ ^ 2 ≤ ∑ m, ∑ n, ξ m * a m n x * ξ n) ∧
          ∀ m n, |a m n x| ≤ Λ) ∧
        (∀ m n, ContDiffOn ℝ 1 (a m n) K) ∧ ContDiffOn ℝ 1 F K ∧
        ∀ (L : Vec d →L[ℝ] ℝ) (k : Fin l),
          let z := fun x => L (u x)
          MemLp (chartDerivativeSource a z k) ⊤ (volume.restrict K) ∧
          ∀ {U : Set (Vec l)}, IsOpen U → U ⊆ K →
            ∀ {φ : Vec l → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ U →
              (∫ x in U, ∑ m, ∑ n, a m n x * chartPartial n (chartPartial k z) x *
                chartPartial m φ x) =
              ∫ x in U, L (F x) * chartPartial k φ x + chartDerivativeSource a z k x * φ x := by
  obtain ⟨δ, c, Λ, hδ, hc, hΛ, h⟩ :=
    exists_c2MinimalLinkGraph_weak_height_equation_on_compact_subset A hmin i hK hsub
  exact ⟨δ, c, Λ, hδ, hc, hΛ, h hK Subset.rfl⟩

end

end Schauder.Analyticity
