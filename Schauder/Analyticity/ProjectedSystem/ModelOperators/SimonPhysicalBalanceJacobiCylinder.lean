import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiIntegral
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiSupport

/-! # Compactly supported weak variations on the finite physical cylinder -/

namespace Schauder.Analyticity
open Filter MeasureTheory Metric Set
open scoped ContDiff Topology
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- Both parameters vary the actual physical fields over the same finite
cylinder. Their mixed weak variation is the difference of the two diagonal
model area Hessians, divided by four. -/
theorem HasSimonGaugeModelGeometry.hasDerivAt_simonPhysicalWeakAreaVariation_onCylinder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (D : AnnularChartCover A) (a α : Point n → Vec d) (b β : Point n → linkDegreeOneSubspace A k)
    (H W : Point n → C(Γ,Vec d)) (R : ℝ) {K : Set (Point n)} (hK : IsCompact K)
    (hKB : K ⊆ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R)
    (has : tsupport a ⊆ K) (hαs : tsupport α ⊆ K) (hbs : tsupport b ⊆ K) (hβs : tsupport β ⊆ K)
    (hHs : tsupport H ⊆ K) (hWs : tsupport W ⊆ K)
    (ha : ∀ p ∈ K, ContDiffAt ℝ 3 a p) (hα : ∀ p ∈ K, ContDiffAt ℝ 3 α p)
    (hb : ∀ p ∈ K, ContDiffAt ℝ 3 b p) (hβ : ∀ p ∈ K, ContDiffAt ℝ 3 β p)
    (hH : ∀ i : Fin A.count, ∀ p ∈ K, ∀ x ∈ (A.param i).source,
      ContDiffAt ℝ 3 (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hW : ∀ i : Fin A.count, ∀ p ∈ K, ∀ x ∈ (A.param i).source,
      ContDiffAt ℝ 3 (fun z : Point n × Vec l => W z.1 (A.param i z.2)) (p,x)) :
    let B := Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R
    HasDerivAt (fun s : ℝ => simonPhysicalWeakAreaVariation A D v B (s • a) α (s • b) β (s • H) W)
      (((∫ p in B, simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v (a+α) (b+β) (H+W)) p)
      - (∫ p in B, simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v (a-α) (b-β) (H-W)) p)) / 4) 0 := by
  intro B
  have hB : MeasurableSet B := measurableSet_Ioo.prod isOpen_ball.measurableSet
  have he := hg.hasDerivAt_simonPhysicalWeakAreaVariation hU h₀ hv D a α b β H W
    hK.measurableSet Subset.rfl hK (fun _ hp => (hKB hp).1.1) ha hα hb hβ hH hW
  have zero {E : Type} [Zero E] {f : Point n → E} (hf : tsupport f ⊆ K) {p} (hp : p ∉ K) :
      f =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (hf h))
  have hplus := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hB hKB
    (f := simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v (a+α) (b+β) (H+W)))
    fun p hp => simonWeightedDisplacedAreaHessian_eq_zero_of_fields
      (by simpa only [add_zero] using (zero has hp.2).add (zero hαs hp.2))
      (by simpa only [add_zero] using (zero hbs hp.2).add (zero hβs hp.2))
      (by simpa only [add_zero] using (zero hHs hp.2).add (zero hWs hp.2))
  have hminus := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (μ := volume) hB hKB
    (f := simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v (a-α) (b-β) (H-W)))
    fun p hp => simonWeightedDisplacedAreaHessian_eq_zero_of_fields
      (by simpa only [sub_zero] using (zero has hp.2).sub (zero hαs hp.2))
      (by simpa only [sub_zero] using (zero hbs hp.2).sub (zero hβs hp.2))
      (by simpa only [sub_zero] using (zero hHs hp.2).sub (zero hWs hp.2))
  rw [hplus,hminus]
  exact he.congr_of_eventuallyEq (Eventually.of_forall
    (simonPhysicalWeakAreaVariation_eq_of_support D a α b β H W hB hKB has hαs hbs hβs hHs hWs))

end
end Schauder.Analyticity
