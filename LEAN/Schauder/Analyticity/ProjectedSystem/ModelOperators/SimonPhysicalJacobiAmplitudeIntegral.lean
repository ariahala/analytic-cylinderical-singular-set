import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxCoefficient
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiSupport
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonShapeCurrent

/-! # The off-shell weak action in the physical amplitude coefficients -/

namespace Schauder.Analyticity
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff
noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 90000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

private theorem integral_cell_amplitudes (D : AnnularChartCover A)
    {B K : Set (Point n)} (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K)
    {m : ℕ} (g : Fin m → Point n → ℝ) (Y : Fin m → Fin D.count → Point n × Vec l → ℝ)
    (hg : ∀ c, ContinuousOn (g c) K)
    (hY : ∀ c j, ContinuousOn (Y c j) (K ×ˢ closedBall (D.center j) (D.radius j))) :
    (∑ j : Fin D.count, ∫ z in B ×ˢ simonPrecompactAngularCell D j, ∑ c, g c z.1 * Y c j z) =
      ∫ p in B, ∑ c, g c p * ∑ j, ∫ x in simonPrecompactAngularCell D j, Y c j (p,x) := by
  let C := simonPrecompactAngularCell D
  let F (c : Fin m) (j : Fin D.count) (z : Point n × Vec l) := g c z.1 * Y c j z
  have hF (c j) : IntegrableOn (F c j) (B ×ˢ C j) := by
    have hC := simonPrecompactAngularCell_subset_closedBall D j
    have hcont := ((hg c).comp continuous_fst.continuousOn (fun z (hz : z ∈ K ×ˢ closedBall (D.center j) (D.radius j)) => hz.1)).mul (hY c j)
    exact (hcont.integrableOn_compact (hK.prod (isCompact_closedBall _ _))).mono_set (prod_mono hBK hC)
  have hi (c j) : IntegrableOn (fun p => ∫ x in C j, F c j (p,x)) B := by
    have h := hF c j
    rw [IntegrableOn,Measure.volume_eq_prod,← Measure.prod_restrict] at h
    exact h.integral_prod_left
  change (∑ j, ∫ z in B ×ˢ C j, ∑ c, F c j z) = _
  calc
    _ = ∑ j, ∑ c, ∫ p in B, ∫ x in C j, F c j (p,x) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_finsetSum _ (fun c _ => hF c j)]
      exact Finset.sum_congr rfl fun c _ => setIntegral_prod _ (hF c j)
    _ = ∫ p in B, ∑ c, ∑ j, ∫ x in C j, F c j (p,x) := by
      rw [Finset.sum_comm, integral_finsetSum _ (fun c _ => integrable_finsetSum _ fun j _ => hi c j)]
      exact Finset.sum_congr rfl fun c _ => (integral_finsetSum _ (fun j _ => hi c j)).symm
    _ = _ := by
      apply setIntegral_congr_fun hB
      intro p _
      simp only [F,integral_const_mul,Finset.mul_sum,C]

/-- For an arbitrary regular (possibly nonstationary) field triple, the
exact weak area first variation is the physical amplitude source paired
with a test plus its fluxes paired with all the test's base derivatives. -/
theorem HasSimonGaugeModelGeometry.simonPhysicalWeakAreaVariation_eq_amplitudeCoefficients
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l+1)
    (D : AnnularChartCover A) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d))
    (φ : Point n → ℝ) (hφ : ContDiff ℝ 1 φ) {B K : Set (Point n)}
    (hB : MeasurableSet B) (hBK : B ⊆ K) (hK : IsCompact K) (hp : ∀ p ∈ K, 0 < p.1)
    (hbU : ∀ p ∈ K, b p ∈ U) (ha : ∀ p ∈ K, DifferentiableAt ℝ a p)
    (hb : ∀ p ∈ K, DifferentiableAt ℝ b p)
    (hH : ∀ i : Fin A.count, ∀ p ∈ K, ∀ x ∈ (A.param i).source,
      DifferentiableAt ℝ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hη : ∀ i : Fin A.count, ∀ x ∈ (A.param i).source, DifferentiableAt ℝ (fun y => η (A.param i y)) x)
    (hpos : ∀ j : Fin D.count, ∀ p ∈ K, ∀ x ∈ closedBall (D.center j) (D.radius j),
      0 < simonPhysicalFieldArea A v a b H p (D.index j) x)
    (hcont : ∀ c j, ContinuousOn (fun z : Point n × Vec l =>
      simonPhysicalAmplitudeChartCoefficient A v hk a b H w β η c (D.index j) z.1 z.2)
      (K ×ˢ closedBall (D.center j) (D.radius j))) :
    simonPhysicalWeakAreaVariation A D v B a (fun p => φ p • w) b (fun p => φ p • β) H (fun p => φ p • η) =
      ∫ p in B, ∑ c, simonBaseTestJet φ c p * simonPhysicalAmplitudeCoefficient A D v hk a b H w β η c p := by
  let Y (c : Fin ((n+1)+1)) (j : Fin D.count) (z : Point n × Vec l) :=
    simonPhysicalAmplitudeChartCoefficient A v hk a b H w β η c (D.index j) z.1 z.2
  have ht (c) : ContinuousOn (simonBaseTestJet φ c) K := by
    induction c using Fin.cases with
    | zero => exact hφ.continuous.continuousOn
    | succ j => exact (hφ.continuous_fderiv (by decide)).clm_apply continuous_const |>.continuousOn
  rw [show (∫ p in B, ∑ c, simonBaseTestJet φ c p * simonPhysicalAmplitudeCoefficient A D v hk a b H w β η c p) =
      ∑ j, ∫ z in B ×ˢ simonPrecompactAngularCell D j, ∑ c, simonBaseTestJet φ c z.1 * Y c j z
      from (integral_cell_amplitudes D hB hBK hK (simonBaseTestJet φ) Y ht hcont).symm]
  apply Finset.sum_congr rfl
  intro j _
  apply setIntegral_congr_fun (hB.prod (measurableSet_simonPrecompactAngularCell D j))
  rintro ⟨p,x⟩ ⟨hpB,hxC⟩
  have hpK := hBK hpB
  have hxL := simonPrecompactAngularCell_subset_closedBall D j hxC
  have hx := closedBall_subset_simonAngularSource D j hxL
  have hdφ := hφ.differentiable one_ne_zero p
  have hex := hη (D.index j) x hx
  have hdη : DifferentiableAt ℝ (fun z : Point n × Vec l => (φ z.1 • η) (A.param (D.index j) z.2)) (p,x) :=
    (hdφ.comp (p,x) differentiableAt_fst).smul (hex.comp (p,x) (f := fun z : Point n × Vec l => z.2) differentiableAt_snd)
  have he := hg.hasDerivAt_physicalFieldArea_eq_covector hU hk a (fun q => φ q • w) b (fun q => φ q • β)
    H (fun q => φ q • η) p (D.index j) (hp p hpK) hx (hbU p hpK) (ha p hpK) (hdφ.smul_const w)
    (hb p hpK) (hdφ.smul_const β) (hH _ p hpK x hx) hdη (hpos j p hpK x hxL)
  dsimp only at he ⊢
  rw [Fin.sum_univ_succ,he.deriv,simonPhysicalFieldJet_amplitude_contraction _ φ w β η p (D.index j) x hdφ hex]
  simp only [Y,simonPhysicalAmplitudeChartCoefficient,simonBaseTestJet,Fin.cases_zero,Fin.cases_succ,
    mul_add,Finset.mul_sum]
  congr 1
  · ring
  · apply Finset.sum_congr rfl
    intro c _
    ring

open private physicalFieldArea_congr from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiSupport

/-- A compact base test localizes the full weak action even for a background
that extends beyond the support of the test. -/
theorem simonPhysicalWeakAreaVariation_eq_on_tsupport (D : AnnularChartCover A)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d)) (φ : Point n → ℝ)
    {V : Set (Point n)} (hV : MeasurableSet V) (hφ : tsupport φ ⊆ V) :
    simonPhysicalWeakAreaVariation A D v V a (fun p => φ p • w) b (fun p => φ p • β) H (fun p => φ p • η) =
    simonPhysicalWeakAreaVariation A D v (tsupport φ) a (fun p => φ p • w) b (fun p => φ p • β) H (fun p => φ p • η) := by
  apply Finset.sum_congr rfl
  intro j _
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hV.prod (measurableSet_simonPrecompactAngularCell D j))
    (prod_mono hφ Subset.rfl)
  rintro ⟨p,x⟩ ⟨hp,hnot⟩
  have hn : p ∉ tsupport φ := fun h => hnot ⟨h,hp.2⟩
  have fixed {Z : Type} [AddCommGroup Z] [Module ℝ Z] (f : Point n → Z) (v : Z) (t : ℝ) :
      f + t • (fun q => φ q • v) =ᶠ[𝓝 p] f := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with q hq
    simp [hq]
  have he : (fun t : ℝ => simonPhysicalFieldArea A v (a+t • (fun q => φ q • w)) (b+t • (fun q => φ q • β))
      (H+t • (fun q => φ q • η)) p (D.index j) x) = fun _ => simonPhysicalFieldArea A v a b H p (D.index j) x :=
    funext fun t => physicalFieldArea_congr (fixed a w t) (fixed b β t) (fixed H η t) _ _
  simp only [he,deriv_const,mul_zero]

/-- The scalar weak expression also localizes, including the derivatives of the test. -/
theorem integral_simonBaseTestJet_eq_on_tsupport (φ : Point n → ℝ) (C : Fin ((n+1)+1) → Point n → ℝ)
    {V : Set (Point n)} (hV : MeasurableSet V) (hφ : tsupport φ ⊆ V) :
    (∫ p in V, ∑ c, simonBaseTestJet φ c p * C c p) =
      ∫ p in tsupport φ, ∑ c, simonBaseTestJet φ c p * C c p := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hV hφ
  intro p hp
  simp [Fin.sum_univ_succ,simonBaseTestJet,dirDeriv,fderiv_of_notMem_tsupport ℝ hp.2,
    image_eq_zero_of_notMem_tsupport hp.2]

end
end Schauder.Analyticity
