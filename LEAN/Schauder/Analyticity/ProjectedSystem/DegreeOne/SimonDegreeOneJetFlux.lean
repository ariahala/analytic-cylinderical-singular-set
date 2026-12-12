import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonDegreeOneEquation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonLabelJetDensity
import Schauder.Analyticity.ProjectedSystem.Translation.SimonShapeTranslationJetFlux

/-! # The principal degree-one flux in the manuscript's normalized jets -/

namespace Schauder.Analyticity

open Metric Set

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The actual degree-one velocity is the label-jet transverse displacement
multiplied by the radius. -/
theorem degreeOneVelocity_eq_smul_labelJetColumnDisplacement
    (u : ↥(linkDegreeOneSubspace A k)) {p : Point n} (hp : p.1 ≠ 0) (θ : Γ) :
    P.degreeOneVelocity u p θ = p.1 • (splitCoords d n).symm
      (simonLabelJetColumnDisplacement v θ (P.gauge p).2 (P.dividedHeight p θ) u, 0) := by
  have hheight : P.height p θ = p.1 • P.dividedHeight p θ := by
    change P.height p θ = p.1 • (p.1⁻¹ • P.height p θ)
    rw [smul_smul, mul_inv_cancel₀ hp, one_smul]
  rw [P.degreeOneVelocity_eq, hheight, ← map_smul ((splitCoords d n).symm)]
  simp only [simonLabelJetColumnDisplacement, Prod.smul_mk, smul_add, smul_zero, map_smul]

/-- The coefficient of the derivative of a degree-one test is radius times
the translation flux in its induced transverse displacement. -/
theorem shapeCoefficient_degreeOne_succ_eq_translationCellFlux
    (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1)) (u : ↥(linkDegreeOneSubspace A k))
    {p : Point n} (hp : p.1 ≠ 0) (x : Vec l) :
    P.shapeCoefficient hk (P.degreeOneVelocity u) i j.succ (p,x) =
      p.1 * P.translationCellFlux hk
        (simonLabelJetColumnDisplacement v (A.param i x) (P.gauge p).2
          (P.dividedHeight p (A.param i x)) u) i j (p,x) :=
  P.shapeCoefficient_succ_eq_smul_translationCellFlux_of_value hk (P.degreeOneVelocity u)
    i j p x p.1 _ (P.degreeOneVelocity_eq_smul_labelJetColumnDisplacement u hp (A.param i x))

/-- The principal coefficient of the degree-one balance is the independent
scaled label-jet derivative, with radial weight `r^(l+1)` and the reference
chart density. -/
theorem shapeCoefficient_degreeOne_succ_eq_labelJetDeriv
    (hk : k = l+1) (i : Fin A.count) (j : Fin (n+1))
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {p : Point n} (hp : p ∈ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    {x : Vec l} (hx : x ∈ (A.param i).source) (hb : (P.gauge p).2 ∈ U)
    (hRank : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i)
      ((simonEuclideanChartCoords n hk).symm (p,x)))) (u : ↥(linkDegreeOneSubspace A k)) :
    P.shapeCoefficient hk (P.degreeOneVelocity u) i j.succ (p,x) =
      p.1 ^ (l+1) * Real.sqrt (linkChartMetric (A.param i) x).det *
        deriv (P.labelJetDensityPath hk i j p x u) 0 := by
  rw [P.shapeCoefficient_degreeOne_succ_eq_translationCellFlux hk i j u hp.1.1.ne' x,
    P.translationCellFlux_eq_jetDeriv hk i j hU hmodel hp hx hb hRank,
    P.labelJetDensityPath_eq_translationJetDensityPath, pow_succ]
  ring

end SimonPhysicalSlice

end

end Schauder.Analyticity
