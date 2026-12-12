import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryChartForcing
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryChartSobolevOrder

/-!
# Local order-two regularity of the complementary Jacobi inverse

The inhomogeneous chart equation gains two local Sobolev orders from
angular `L²` data. Its scalar principal operator acts separately on the
coordinates, while the coupled terms contain at most one derivative.
-/

namespace Schauder.Analyticity

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A solution of the forced chart system with `L²` values and datum has
two local Sobolev derivatives, in each ambient component. -/
theorem isLocallySobolevAt_two_of_linkJacobi_chart_forcing
    (A : LinkAtlas l Γ) (i : Fin A.count) (Ω : Opens (Vec l))
    (hc : IsCompact (closure (Ω : Set (Vec l))))
    (hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source)
    {a : (Fin 2 → Fin l) → Vec l → ℝ} {b : Fin d → Fin l → Fin d → Vec l → ℝ}
    {c : Fin d → Fin d → Vec l → ℝ}
    (ha : ∀ I, ContDiff ℝ ∞ (a I)) (hb : ∀ j q k, ContDiff ℝ ∞ (b j q k))
    (hz : ∀ j k, ContDiff ℝ ∞ (c j k))
    (hPrincipal : ∀ I p, p ∈ Ω → a I p = Real.sqrt (linkChartMetric (A.param i) p).det *
      (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1))
    (u f : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω))
    (hEq : ∀ j : Fin d,
      linkJacobiChartDistribution ha hb hz (linkChartCoordDistribution Ω u) j =
        linkChartCoordDistribution Ω (fun p => Real.sqrt (linkChartMetric (A.param i) p).det • f p) j)
    {x : Vec l} (hx : x ∈ Ω) (j : Fin d) :
    (linkChartCoordDistribution Ω u j).IsLocallySobolevAt 2 x := by
  let μ := (volume : Measure (Vec l)).restrict Ω
  let ρ (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
  let coord (k : Fin d) : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj k)
  let F := linkChartCoordDistribution Ω (fun p => ρ p • f p)
  have hForcing (k : Fin d) : (F k).IsLocallySobolevAt 0 x := by
    obtain ⟨_, M, _, _, hM⟩ := A.exists_chartDensity_bounds_on_compact i hc hsource
    have hρ : ContinuousOn ρ Ω := (A.continuousOn_chartDensity i).mono (subset_closure.trans hsource)
    have hData : MemLp (fun p => coord k (f p)) 2 μ := (coord k).comp_memLp f
    have hWeighted : MemLp (fun p => ρ p • coord k (f p)) 2 μ := by
      apply hData.of_le_mul ((hρ.aestronglyMeasurable Ω.isOpen.measurableSet).smul
        hData.aestronglyMeasurable) (c := M)
      filter_upwards [ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with p hp
      change ‖ρ p • coord k (f p)‖ ≤ M * ‖coord k (f p)‖
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ ρ p from Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right (hM p (subset_closure hp)).2 (norm_nonneg _)
    apply isLocallySobolevAt_zero_of_memLp_restrict _ hx
    have heq : (fun p => (((ρ p • f p) k : ℝ) : ℂ)) = fun p => ρ p • coord k (f p) :=
      funext fun p => map_smul (coord k) (ρ p) (f p)
    rw [heq]
    exact hWeighted
  simpa only [Nat.cast_zero, zero_add] using
    isLocallySobolevAt_add_two_of_linkJacobi_chart_forcing_lp A i Ω hc hsource ha hb hz
      hPrincipal u hEq hx 0 hForcing j

/-- The complementary weak inverse has locally order-two Sobolev chart
values for every angular `L²` datum in the degree-one complement. -/
theorem exists_linkDegreeOneComplement_shiftedJacobi_locallySobolev_two (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    let C := (linkDegreeOneOrderZeroSubspace A k)ᗮ
    let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
    ∃ W : C →L[ℝ] LinkSobolev A 1,
      (∀ f : C, L (W f) ∈ C) ∧
      ∀ (i : Fin A.count) (Ω : Opens (Vec l)) (_hc : IsCompact (closure (Ω : Set (Vec l))))
        (_hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source),
        ∃ P : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω),
          (∀ U : SmoothNormalSection A, P (smoothLinkSobolev A hsphere 0 U)
            =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => (U.val (A.param i p)).val) ∧
          ∀ (f : C) (x : Vec l), x ∈ Ω → ∀ j : Fin d,
            (linkChartCoordDistribution Ω (P (L (W f))) j).IsLocallySobolevAt 2 x := by
  intro C L
  obtain ⟨W, hW, hChart⟩ := exists_linkDegreeOneComplement_shiftedJacobi_chartInverse A hsphere k
  refine ⟨W, hW, fun i Ω hc hsource => ?_⟩
  obtain ⟨P, a, b, c, ha, hb, hz, hP, hPrincipal, hEq⟩ := hChart i Ω hc hsource
  exact ⟨P, hP, fun f _ hx j => isLocallySobolevAt_two_of_linkJacobi_chart_forcing A i Ω hc hsource
    ha hb hz hPrincipal (P (L (W f))) (P f.val) (hEq f) hx j⟩

end Schauder.Analyticity
