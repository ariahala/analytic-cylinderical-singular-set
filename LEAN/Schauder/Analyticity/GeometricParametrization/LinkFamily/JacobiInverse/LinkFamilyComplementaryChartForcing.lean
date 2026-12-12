import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryResolvent
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventWeakChart

/-! The complementary Jacobi inverse satisfies a forced equation in every precompact link chart. -/

namespace Schauder.Analyticity

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Choose one bounded weak inverse on the degree-one complement. In each
precompact chart its solutions satisfy the distributional Jacobi system with
the density-weighted restriction of the datum. -/
theorem exists_linkDegreeOneComplement_shiftedJacobi_chartInverse (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    let C := (linkDegreeOneOrderZeroSubspace A k)ᗮ
    let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
    ∃ W : C →L[ℝ] LinkSobolev A 1,
      (∀ f : C, L (W f) ∈ C) ∧
      ∀ (i : Fin A.count) (Ω : Opens (Vec l)) (_hc : IsCompact (closure (Ω : Set (Vec l))))
        (_hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source),
        let ρ (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
        ∃ (P : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω))
          (a : (Fin 2 → Fin l) → Vec l → ℝ) (b : Fin d → Fin l → Fin d → Vec l → ℝ)
          (c : Fin d → Fin d → Vec l → ℝ)
          (ha : ∀ I, ContDiff ℝ ∞ (a I)) (hb : ∀ j q r, ContDiff ℝ ∞ (b j q r))
          (hz : ∀ j r, ContDiff ℝ ∞ (c j r)),
          (∀ U : SmoothNormalSection A, P (smoothLinkSobolev A hsphere 0 U)
            =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => (U.val (A.param i p)).val) ∧
          (∀ I p, p ∈ Ω → a I p = ρ p *
            (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1)) ∧
          ∀ (f : C) (j : Fin d),
            linkJacobiChartDistribution ha hb hz (linkChartCoordDistribution Ω (P (L (W f)))) j =
              linkChartCoordDistribution Ω (fun p => ρ p • P f.val p) j := by
  intro C L
  obtain ⟨s, W, _, hW⟩ := exists_linkDegreeOneComplement_shiftedJacobi_weakInverse A hsphere k
  refine ⟨W, fun f => (hW f).1, ?_⟩
  intro i Ω hc hsource
  obtain ⟨P, a, b, c, ha, hb, hz, hP, hA, hForce⟩ :=
    A.exists_linkJacobi_inhomogeneous_weak_chart_system hsphere i Ω hc hsource s
      (s + ((k : ℝ) - 1))
  exact ⟨P, a, b, c, ha, hb, hz, hP, hA, fun f => hForce (L (W f)) f.val (hW f).2⟩

end Schauder.Analyticity
