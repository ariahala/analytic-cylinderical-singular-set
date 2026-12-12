import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenTangentParameterJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.SimonLinkFamilyIdentification

/-! # Hölder variation of the horizontal tangent graphs along Simon's spine -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- On the doubled spine ball all spatial jets of Simon's actual tangent
height vary with the Hölder exponent of the cylinder parameters. The ordinary
jets also decay at the origin, where the tangent cylinder is the reference. -/
theorem AnnularChartCover.exists_simon_frozenTangentHeight_holder_bounds
    (C : AnnularChartCover A) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hv : v 0 = 0)
    (hΘ : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
      (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) :
    ∃ r > 0, ∃ H : ℕ → ℝ, (∀ m, 0 ≤ H m) ∧
      ∀ (chart : NormalizedLinkChart A k) (M : VarifoldMeasure (d+n))
        (Φ : Vec n → Vec d) (b : Vec n → chart.domain) (σ τ K ε : ℝ) (bound : ℕ → ℝ → ℝ),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ K*ε → K*ε ≤ r →
        SimonData chart M Φ b σ τ K ε bound → SimonLinkFamilyAgreement chart U v b τ →
        ∀ i : Fin C.count,
        let f (y : Vec n) := unitAnnulusHorizontalChartField A (C.index i)
          (tangentHorizontalHeight (fderiv ℝ Φ y) (linkDirection (chart.height (b y)).val))
        ∀ p ∈ unitAnnulusClosedChartCore (n := n) C i (1/3) 3 3,
          ∀ y ∈ ball 0 (2*τ), ∀ m,
            ‖iteratedFDeriv ℝ m (f y) p‖ ≤ H m * (K*ε*‖y‖^σ) ∧
            ∀ y' ∈ ball 0 (2*τ),
              ‖iteratedFDeriv ℝ m (f y - f y') p‖ ≤ H m * (K*ε*dist y y'^σ) := by
  obtain ⟨r, hr, _, H, hH, hJets⟩ :=
    C.exists_tangentHorizontalHeight_parameter_jet_bounds n hsphere hU h0 v hv hΘ
  refine ⟨r, hr, H, hH, ?_⟩
  intro chart M Φ b σ τ K ε bound hσ hτ hτ₁ hK hsmall hs ha
  let P := (Vec n →L[ℝ] Vec d) × ↥(linkDegreeOneSubspace A k)
  let t (y : Vec n) : P := (fderiv ℝ Φ y,(b y).val)
  have htz : t 0 = 0 := Prod.ext hs.tilt_zero hs.link_zero
  have hsize (y : Vec n) (hy : y ∈ ball 0 (2*τ)) : ‖t y‖ ≤ K*ε*‖y‖^σ := by
    have h : ‖t y-t 0‖ ≤ K*ε*dist y 0^σ :=
      hs.parameters_holder y hy 0 (mem_ball_self (by linarith only [hτ]))
    simpa only [htz, sub_zero, dist_zero_right] using h
  have hmem (y : Vec n) (hy : y ∈ ball 0 (2*τ)) : t y ∈ closedBall 0 r :=
    mem_closedBall_zero_iff.mpr ((hsize y hy).trans
      ((mul_le_of_le_one_right hK (Real.rpow_le_one (norm_nonneg y)
        ((mem_ball_zero_iff.mp hy).le.trans hτ₁) hσ)).trans hsmall))
  intro i f p hp y hy m
  have heq (a : Vec n) (h : a ∈ ball 0 (2*τ)) :
      f a = frozenTangentHeightChart A v (C.index i) (t a) := by
    dsimp only [f, frozenTangentHeightChart, t]
    rw [ha.height_eq a h]
  have h := hJets (t y) (hmem y hy) i p hp
  rw [heq y hy]
  refine ⟨(h.2.1 m).trans (mul_le_mul_of_nonneg_left (hsize y hy) (hH m)), ?_⟩
  intro y' hy'
  rw [heq y' hy']
  exact (h.2.2 (t y') (hmem y' hy') m).trans
    (mul_le_mul_of_nonneg_left (hs.parameters_holder y hy y' hy') (hH m))

end Schauder.Analyticity
