import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobiDensity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelIntegratedSliceArea

/-! # Localizing the physical weak variation and its model Hessian -/

namespace Schauder.Analyticity
set_option maxHeartbeats 1000000
set_option cleanup.letToHave false
open Filter Set MeasureTheory
open scoped Topology
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

private theorem physicalFieldArea_congr {a a' : Point n → Vec d}
    {b b' : Point n → linkDegreeOneSubspace A k} {H H' : Point n → C(Γ,Vec d)}
    {p : Point n} (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') (hH : H =ᶠ[𝓝 p] H')
    (i : Fin A.count) (x : Vec l) :
    simonPhysicalFieldArea A v a b H p i x = simonPhysicalFieldArea A v a' b' H' p i x := by
  let Y (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
      (q : Point n) (θ : Γ) := (simonSlicePoint v H (fun y => (a y,b y)) q θ).1 - q.1 • θ.val
  have he : Y a b H =ᶠ[𝓝 p] Y a' b' H' := by
    filter_upwards [ha,hb,hH] with q h₁ h₂ h₃
    funext θ
    simp only [Y,simonSlicePoint,h₁,h₂,h₃]
  have hf : simonHorizontalAccelerationFrame A (Y a b H) p i x =
      simonHorizontalAccelerationFrame A (Y a' b' H') p i x := by
    funext j
    cases j with
    | inl j =>
      have hbase : (fun q => Y a b H q (A.param i x)) =ᶠ[𝓝 p] (fun q => Y a' b' H' q (A.param i x)) :=
        he.mono fun q hq => congrFun hq (A.param i x)
      exact congrArg (fun L : Point n →L[ℝ] Vec d => (splitCoords d n).symm (L (coordDir n j),0))
        (hbase.fderiv_eq (𝕜 := ℝ))
    | inr j => simp only [simonHorizontalAccelerationFrame,Sum.elim_inr,he.eq_of_nhds]
  change Real.sqrt (Matrix.gram ℝ (fun j => _ + simonHorizontalAccelerationFrame A (Y a b H) p i x j)).det / _ =
    Real.sqrt (Matrix.gram ℝ (fun j => _ + simonHorizontalAccelerationFrame A (Y a' b' H') p i x j)).det / _
  rw [hf]

/-- The positive-cylinder Hessian vanishes away from the spatial support of
the three input fields, even before angular integration. -/
theorem simonWeightedDisplacedAreaHessian_eq_zero_of_fields
    {p : Point n} {a : Point n → Vec d} {b : Point n → linkDegreeOneSubspace A k} {H : Point n → C(Γ,Vec d)}
    (ha : a =ᶠ[𝓝 p] 0) (hb : b =ᶠ[𝓝 p] 0) (hH : H =ᶠ[𝓝 p] 0) :
    simonWeightedDisplacedAreaHessian A k (simonModelSliceDisplacement v a b H) p = 0 := by
  have he (i : Fin A.count) (x : Vec l) : simonModelDisplacedAreaDensity A
      (simonModelSliceDisplacement v a b H) p i x = fun _ => simonPhysicalFieldArea A v 0 0 0 p i x := by
    funext t
    rw [simonModelDisplacedAreaDensity_eq_physicalFieldArea]
    apply physicalFieldArea_congr
    · exact ha.mono fun q hq => (congrArg (t • ·) hq).trans (smul_zero t)
    · exact hb.mono fun q hq => (congrArg (t • ·) hq).trans (smul_zero t)
    · filter_upwards [hH] with q hq
      apply ContinuousMap.ext
      intro θ
      change t • H q θ = 0
      rw [hq]
      exact smul_zero t
  simp [simonWeightedDisplacedAreaHessian,simonModelDisplacedAreaHessian,he]

/-- Localizing all fields to a compact subset of a cylinder gives the same
exact test first variation on the whole cylinder. -/
theorem simonPhysicalWeakAreaVariation_eq_of_support (D : AnnularChartCover A)
    (a α : Point n → Vec d) (b β : Point n → linkDegreeOneSubspace A k) (H W : Point n → C(Γ,Vec d))
    {B K : Set (Point n)} (hB : MeasurableSet B) (hKB : K ⊆ B)
    (ha : tsupport a ⊆ K) (hα : tsupport α ⊆ K) (hb : tsupport b ⊆ K) (hβ : tsupport β ⊆ K)
    (hH : tsupport H ⊆ K) (hW : tsupport W ⊆ K) (s : ℝ) :
    simonPhysicalWeakAreaVariation A D v B (s • a) α (s • b) β (s • H) W =
      simonPhysicalWeakAreaVariation A D v K (s • a) α (s • b) β (s • H) W := by
  apply Finset.sum_congr rfl
  intro i _
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hB.prod (measurableSet_simonPrecompactAngularCell D i))
    (prod_mono hKB Subset.rfl)
  rintro ⟨p,x⟩ ⟨hpx,hnot⟩
  have hn : p ∉ K := fun hp => hnot ⟨hp,hpx.2⟩
  have zero {E : Type} [AddCommGroup E] [Module ℝ E] {f g : Point n → E}
      (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) (t : ℝ) :
      s • f + t • g =ᶠ[𝓝 p] (0 : Point n → E) := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (fun hp => hn (hf hp)),
      notMem_tsupport_iff_eventuallyEq.mp (fun hp => hn (hg hp))] with q h₁ h₂
    simp [h₁,h₂]
  have he : (fun t : ℝ => simonPhysicalFieldArea A v (s • a + t • α) (s • b + t • β)
      (s • H + t • W) p (D.index i) x) = fun _ => simonPhysicalFieldArea A v 0 0 0 p (D.index i) x :=
    funext fun t => physicalFieldArea_congr (zero ha hα t) (zero hb hβ t) (zero hH hW t) _ _
  simp only [he,deriv_const,mul_zero]

end
end Schauder.Analyticity
