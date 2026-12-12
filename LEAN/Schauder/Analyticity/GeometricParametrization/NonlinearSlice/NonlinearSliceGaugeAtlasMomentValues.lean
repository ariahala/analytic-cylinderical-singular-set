import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeEndpointFields
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeMoments
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet

/-! # Angular gauge moments of the two physical endpoint fields -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompactSpace Γ]
variable {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
variable {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
variable {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
variable {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}

/-- Continuous angular normal displacement of a physical intersection at a prescribed trial. -/
def UnitAnnulusGaugeEndpointFields.normalMap (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a)
    (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) (x : UnitAnnulusGaugeParameters B d n)
    (hr : x.2.2.1 ∈ Icc (1/2) 2) (hy : x.2.2.2 ∈ closedBall 0 1)
    (hu : ‖x.1‖ < D.threshold) (hb : ‖x.2.1‖ < D.threshold) : C(Γ, Vec d) :=
  ⟨unitAnnulusRootNormalAt F.root t x, F.continuousAngle t ht x hr hy hu hb⟩

/-- On the whole closed annulus core, the two angular moments of the actual endpoint
fields differ by at most the physical displacement bound times a fixed operator norm. -/
theorem UnitAnnulusGaugeEndpointFields.norm_moments_sub_le
    (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (ha : 0 ≤ a) (x : UnitAnnulusGaugeParameters B d n)
    (hr : x.2.2.1 ∈ Icc (1/2) 2) (hy : x.2.2.2 ∈ closedBall 0 1)
    (hu : ‖x.1‖ < D.threshold) (hb : ‖x.2.1‖ < D.threshold) :
    let Q := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
    let ν₀ := F.normalMap 0 (by constructor <;> norm_num) x hr hy hu hb
    let ν₁ := F.normalMap 1 (by constructor <;> norm_num) x hr hy hu hb
    ‖Q ν₁ - Q ν₀‖ ≤ (‖Q‖ * D.bound 0) * a := by
  intro Q ν₀ ν₁
  have hν : ‖ν₁ - ν₀‖ ≤ D.bound 0 * a :=
    (ContinuousMap.norm_le _ (mul_nonneg (D.bound_nonneg 0) ha)).2
      (fun θ => F.value_sub_le x θ hr hy hu hb)
  rw [← Q.map_sub, mul_assoc]
  exact (Q.le_opNorm _).trans (mul_le_mul_of_nonneg_left hν (ContinuousLinearMap.opNorm_nonneg Q))

end Schauder.Analyticity
