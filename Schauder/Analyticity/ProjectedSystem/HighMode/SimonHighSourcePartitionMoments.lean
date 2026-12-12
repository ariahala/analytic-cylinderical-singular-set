import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceChartPairing
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevIdentification
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceRemainderLocality

/-! # The sum of the base and zero-column Taylor moments -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module Set
open scoped InnerProductSpace

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- In the smooth partition the normalized base coefficient is paired
directly with the value of the high test. -/
def simonHighBasePartitionIntegrand (D : AnnularChartCover A) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (η : SmoothNormalSection A) (i : Fin D.count) (x : Vec l) : ℝ :=
  let θ := A.param (D.index i) x
  D.angularAdjointPartition i θ *
    simonHighBaseDivergenceRemainder v hk a b H p (D.index i) x (η.val θ).val

/-- After angular integration by parts the zero column gives the height
value minus the ordinary angular divergence. -/
def simonHighZeroColumnPartitionIntegrand (D : AnnularChartCover A) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (η : SmoothNormalSection A) (i : Fin D.count) (x : Vec l) : ℝ :=
  let θ := A.param (D.index i) x
  let w := (η.val θ).val
  let z := simonTranslationCovariantTrialJet A a b H p (D.index i) x
  D.angularAdjointPartition i θ *
    (simonHighHeightValueRemainder v hk (D.index i) x z w -
      ⟪WithLp.toLp 2 (fun c : Fin d => simonHighAngularDivergenceRemainder v hk a b H p (D.index i) c x),
        w⟫_ℝ)

/-- The chart pairing of the assembled Euler remainder is the normalized
base moment minus the integrated zero-column moment. -/
theorem simonHighCombinedChartMoment_eq_base_sub_zero (D : AnnularChartCover A) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (η : SmoothNormalSection A)
    (hC : ∀ i x, x ∈ ball (D.center i) (D.radius i) → ∀ j,
      DifferentiableAt ℝ (fun q => simonHighBaseCurrentRemainderCovector v hk j (D.index i) x
        (simonTranslationCovariantTrialJet A a b H q (D.index i) x)) p)
    (hB : ∀ i, IntegrableOn (simonHighBasePartitionIntegrand (v := v) D hk a b H p η i)
      (ball (D.center i) (D.radius i)))
    (hZ : ∀ i, IntegrableOn (simonHighZeroColumnPartitionIntegrand (v := v) D hk a b H p η i)
      (ball (D.center i) (D.radius i))) :
    simonHighCombinedChartMoment D v hk a b H p η =
      (∑ i, ∫ x in ball (D.center i) (D.radius i), simonHighBasePartitionIntegrand (v := v) D hk a b H p η i x) -
        (∑ i, ∫ x in ball (D.center i) (D.radius i), simonHighZeroColumnPartitionIntegrand (v := v) D hk a b H p η i x) := by
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_sub (hB i) (hZ i)]
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  let θ := A.param (D.index i) x
  letI := A.chartedSpace
  change D.angularAdjointPartition i θ *
      ⟪simonHighCombinedChartRemainder v hk a b H p (D.index i) x, (η.val θ).val⟫_ℝ =
    simonHighBasePartitionIntegrand D hk a b H p η i x -
      simonHighZeroColumnPartitionIntegrand D hk a b H p η i x
  rw [inner_simonHighCombinedChartRemainder v hk a b H p (D.index i) x _ (hC i x hx)]
  simp only [simonHighBasePartitionIntegrand, simonHighZeroColumnPartitionIntegrand]
  ring

/-- Subtracting the constant and linear terms of the Euler balance commutes
with taking the difference of the differentiable base and zero columns. -/
theorem eulerTaylorRemainder_eq_sub {B Z : ℝ → ℝ}
    (hB : DifferentiableAt ℝ B 0) (hZ : DifferentiableAt ℝ Z 0) :
    (B - Z) 1 - (B - Z) 0 - deriv (B - Z) 0 =
      (B 1 - B 0 - deriv B 0) - (Z 1 - Z 0 - deriv Z 0) := by
  rw [deriv_sub hB hZ]
  simp only [Pi.sub_apply]
  ring

/-- The two normalized physical column identities give the complete tested
Euler Taylor remainder in the smooth partition used by the Sobolev lift. -/
theorem simonHighEulerTaylor_eq_combinedChartMoment_of_columns
    (D : AnnularChartCover A) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (η : SmoothNormalSection A)
    (hC : ∀ i x, x ∈ ball (D.center i) (D.radius i) → ∀ j,
      DifferentiableAt ℝ (fun q => simonHighBaseCurrentRemainderCovector v hk j (D.index i) x
        (simonTranslationCovariantTrialJet A a b H q (D.index i) x)) p)
    (hBaseInt : ∀ i, IntegrableOn (simonHighBasePartitionIntegrand (v := v) D hk a b H p η i)
      (ball (D.center i) (D.radius i)))
    (hZeroInt : ∀ i, IntegrableOn (simonHighZeroColumnPartitionIntegrand (v := v) D hk a b H p η i)
      (ball (D.center i) (D.radius i))) :
    let B := simonHighEulerBaseAmplitude A D v hk a b H p η
    let Z := simonHighEulerZeroAmplitude A D v hk a b H p η
    let E (t : ℝ) := simonPhysicalTestedBalance A D v hk (t • a) (t • b) (t • H) 0 0
      (simonJacobiFixedField A η) p / p.1 ^ (k - 2)
    DifferentiableAt ℝ B 0 → DifferentiableAt ℝ Z 0 →
    B 1 - B 0 - deriv B 0 =
      (∑ i, ∫ x in ball (D.center i) (D.radius i), simonHighBasePartitionIntegrand (v := v) D hk a b H p η i x) →
    Z 1 - Z 0 - deriv Z 0 =
      (∑ i, ∫ x in ball (D.center i) (D.radius i), simonHighZeroColumnPartitionIntegrand (v := v) D hk a b H p η i x) →
    E 1 - E 0 - deriv E 0 = simonHighCombinedChartMoment D v hk a b H p η := by
  intro B Z E hBd hZd hb hz
  have hE : E = B - Z := by
    funext t
    simp only [E, B, Z, simonPhysicalTestedBalance, simonHighEulerBaseAmplitude,
      simonHighEulerZeroAmplitude, sub_div, Pi.sub_apply]
  rw [hE, eulerTaylorRemainder_eq_sub hBd hZd, hb, hz]
  exact (simonHighCombinedChartMoment_eq_base_sub_zero D hk a b H p η hC hBaseInt hZeroInt).symm

end
end Schauder.Analyticity
