import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiNamedAmplitude
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiNamedCoefficients

/-! # The physical amplitude coefficients as the named intrinsic currents -/

namespace Schauder.Analyticity
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 90000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- At each positive-radius point of a regular embedded physical slice, the
off-shell scalar coefficients recover the named translation, degree-one and
normal-height currents and sources with their exact radial powers. -/
theorem physicalAmplitudeCoefficient_eq_intrinsicModes
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) (p : SimonAnnularCenter n τ)
    (w : Vec d) (u : linkDegreeOneSubspace A k) (η : SmoothNormalSection A) (j : Fin (n+1)) :
    let C := fun w u η c => simonPhysicalAmplitudeCoefficient A D v hk
      (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height w u η c p.val
    C w 0 0 0 = 0 ∧
    C w 0 0 j.succ = p.val.1^l * P.intrinsicTranslationCurrent D hk w j p.val ∧
    C 0 u 0 0 = p.val.1^l * P.intrinsicDegreeOneSource D hk u p.val ∧
    C 0 u 0 j.succ = p.val.1^k * P.intrinsicDegreeOneCurrent D hk u j p.val ∧
    C 0 0 (simonJacobiFixedField A η) 0 = (p.val.1^l / p.val.1) * P.intrinsicNormalHeightCoefficient D hk η 0 p.val ∧
    C 0 0 (simonJacobiFixedField A η) j.succ = p.val.1^l * P.intrinsicNormalHeightCoefficient D hk η j.succ p.val := by
  intro C
  let T := simonEuclideanChartCoords n hk
  have rank (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i) (T.symm (p.val,x))) := by
    apply (P.euclideanLinkChart_smooth_fullRank hk i (E.smooth_immersion i) ?_).2
    change T (T.symm (p.val,x)) ∈ _ ×ˢ _
    rw [T.apply_symm_apply]
    exact ⟨p.property,hx⟩
  let Z := fun w u η c i x => simonPhysicalAmplitudeChartCoefficient A v hk
    (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height w u η c i p.val x
  have cell (w u η c) (g : Fin A.count → Vec l → ℝ)
      (h : ∀ i x, x ∈ (A.param i).source → Z w u η c i x = g i x) :
      C w u η c = ∑ a, ∫ x in simonPrecompactAngularCell D a, g (D.index a) x := by
    apply Finset.sum_congr rfl
    intro a _
    apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D a)
    exact fun x hx => h _ _ (closedBall_subset_simonAngularSource D a (simonPrecompactAngularCell_subset_closedBall D a hx))
  have rows {i : Fin A.count} {x : Vec l} (hx : x ∈ (A.param i).source) :=
    E.physicalAmplitudeChartCoefficient_eq_modePaths hk hU hg p (hb p) i hx w u η j
  have he : k-1 = l := by omega
  have den (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      p.val.1^l * Real.sqrt (linkChartMetric (A.param i) x).det ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ p.property.1.1.ne') (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
  have hδ := E.weightedDegreeOneCoefficients_eq hk hU hg hb p u
  have hH := E.weightedShapeCoefficient_normalHeight_eq hk p η hU hg hb p.property
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [integral_zero,Finset.sum_const_zero] using cell w 0 0 0 (fun _ _ => 0) (fun _ _ hx => (rows hx).1)
  · rw [← E.precompactWeightedTranslationCurrent_eq_radialPower_mul hk w j hU hg p.property (hb p)]
    apply cell w 0 0 j.succ (fun i x => P.translationCellFlux hk w i j (p.val,x))
    intro i x hx
    exact (rows hx).2.1.trans (by rw [he]; exact (P.translationCellFlux_eq_jetDeriv hk i j hU hg p.property hx (hb p) (rank i x hx) w).symm)
  · rw [← hδ.2]
    apply cell 0 u 0 0 (fun i x => P.shapeCoefficient hk (P.degreeOneVelocity u) i 0 (p.val,x))
    intro i x hx
    refine (rows hx).2.2.1.trans ?_
    rw [he,(P.hasDerivAt_degreeOneValueJetDensityPath E hk i hU hg hb p.property hx u).deriv]
    exact mul_div_cancel₀ _ (den i x hx)
  · rw [← hδ.1 j]
    apply cell 0 u 0 j.succ (fun i x => P.shapeCoefficient hk (P.degreeOneVelocity u) i j.succ (p.val,x))
    intro i x hx
    refine (rows hx).2.2.2.1.trans ?_
    rw [he,P.shapeCoefficient_degreeOne_succ_eq_labelJetDeriv hk i j hU hg p.property hx (hb p) (rank i x hx) u,pow_succ]
    ring
  · have hHz := hH 0
    simp only [Fin.cases_zero] at hHz
    rw [← hHz]
    apply cell 0 0 (simonJacobiFixedField A η) 0 (fun i x => P.shapeCoefficient hk (P.normalHeightShape η) i 0 (p.val,x))
    intro i x hx
    refine (rows hx).2.2.2.2.1.trans ?_
    rw [he,(P.hasDerivAt_normalHeightJetDensityPath hk i η hU hg p.property hx (hb p) (rank i x hx) 0).deriv,Fin.cases_zero]
    field_simp [den i x hx,p.property.1.1.ne']
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (A.posDef_chartMetric hx).det_pos).ne'
  · have hHs := hH j.succ
    simp only [Fin.cases_succ,div_one] at hHs
    rw [← hHs]
    apply cell 0 0 (simonJacobiFixedField A η) j.succ (fun i x => P.shapeCoefficient hk (P.normalHeightShape η) i j.succ (p.val,x))
    intro i x hx
    refine (rows hx).2.2.2.2.2.trans ?_
    rw [he,(P.hasDerivAt_normalHeightJetDensityPath hk i η hU hg p.property hx (hb p) (rank i x hx) j.succ).deriv,Fin.cases_succ]
    exact mul_div_cancel₀ _ (den i x hx)

end SimonPhysicalSlice.EmbeddedRegularSlice
end
end Schauder.Analyticity
