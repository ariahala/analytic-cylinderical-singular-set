import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointField
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonLinkAngularAdjoint
import Schauder.Analysis.Calculus.LineIBPFinsetOnSupport
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxFormula
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

/-! # Classical normal adjoint for a smooth angular flux -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

open private coordExpansion from Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxFormula
open private contDiffOn_chartDensity
  from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients

section CoordinatePairing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- The ordinary angular flux includes chart volume and the scaling of the
angular test derivative in the physical first jet. -/
def simonRawAngularFluxComponent (A : LinkAtlas l Γ) (i : Fin A.count) (x : Vec l)
    (s : ℝ) (Q : SimonAreaFirstJet E n d l →L[ℝ] ℝ) (a : Fin l) (b : Fin d) : ℝ :=
  Real.sqrt (linkChartMetric (A.param i) x).det * Q (s • simonAngularFluxDirection a b)

theorem contDiffOn_simonRawAngularFluxComponent (A : LinkAtlas l Γ) (i : Fin A.count)
    (s : ℝ) (Q : Vec l → SimonAreaFirstJet E n d l →L[ℝ] ℝ)
    (hQ : ContDiffOn ℝ 1 Q (A.param i).source) (a : Fin l) (b : Fin d) :
    ContDiffOn ℝ 1 (fun x => simonRawAngularFluxComponent A i x s (Q x) a b)
      (A.param i).source := by
  have hμ : ContDiffOn ℝ 1 (fun x => Real.sqrt (linkChartMetric (A.param i) x).det)
      (A.param i).source := (contDiffOn_chartDensity A i).of_le (by simp)
  have he := (ContinuousLinearMap.apply ℝ ℝ
    (s • simonAngularFluxDirection (E := E) (n := n) a b)).contDiff.comp_contDiffOn hQ
  exact hμ.mul he

private theorem simonRawAngularFluxComponent_contraction (A : LinkAtlas l Γ) (i : Fin A.count)
    (x : Vec l) (s : ℝ) (Q : SimonAreaFirstJet E n d l →L[ℝ] ℝ) (L : Vec l →L[ℝ] Vec d) :
    Real.sqrt (linkChartMetric (A.param i) x).det * Q (simonAreaAngularGradientSlot (s • L)) =
      ∑ a : Fin l, ∑ b : Fin d, (L (EuclideanSpace.single a 1)) b *
        simonRawAngularFluxComponent A i x s Q a b := by
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let T := s • Q.comp simonAreaAngularGradientSlot.toContinuousLinearMap
  have hQL : Q (simonAreaAngularGradientSlot (s • L)) = T L := by
    rw [map_smul, map_smul]
    rfl
  change μ * Q (simonAreaAngularGradientSlot (s • L)) = _
  rw [hQL]
  conv_lhs => rw [← sum_chartCoordinateVariation L, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let R := ContinuousLinearMap.smulRightL ℝ (Vec l) (Vec d) (EuclideanSpace.proj a)
  let C := T.comp R
  change μ * C (L (EuclideanSpace.single a 1)) = _
  rw [coordExpansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  have hC : C (EuclideanSpace.single b 1) = Q (s • simonAngularFluxDirection a b) := by
    rw [map_smul]
    rfl
  rw [hC]
  change μ * (_ * Q (s • simonAngularFluxDirection a b)) =
    _ * (μ * Q (s • simonAngularFluxDirection a b))
  ring

/-- The angular slot of the ordinary area covector contracts with the raw
chart derivative of a smooth normal test. No projection of this derivative
is required for the ordinary field jet. -/
theorem simonRawAngularFluxComponent_chartPairing (A : LinkAtlas l Γ) (i : Fin A.count)
    (x : Vec l) (hx : x ∈ (A.param i).source) (s : ℝ)
    (Q : Vec l → SimonAreaFirstJet E n d l →L[ℝ] ℝ) (u : SmoothNormalSection A) :
    Real.sqrt (linkChartMetric (A.param i) x).det *
      Q x (simonAreaAngularGradientSlot (s • fderiv ℝ (fun y => (u.val (A.param i y)).val) x)) =
      AnnularChartCover.chartAngularTestPairing i
        (fun b a y => simonRawAngularFluxComponent A i y s (Q y) a b) u x := by
  let U := fun y => (u.val (A.param i y)).val
  have hu : DifferentiableAt ℝ U x :=
    ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by simp)
  have he (b : Fin d) (a : Fin l) :
      fderiv ℝ (fun y => U y b) x (EuclideanSpace.single a 1) =
        (fderiv ℝ U x (EuclideanSpace.single a 1)) b := by
    change fderiv ℝ ((EuclideanSpace.proj b) ∘ U) x (EuclideanSpace.single a 1) = _
    rw [(EuclideanSpace.proj b).fderiv_comp_left hu]
    rfl
  rw [simonRawAngularFluxComponent_contraction]
  unfold AnnularChartCover.chartAngularTestPairing
  calc
    _ = ∑ b : Fin d, ∑ a : Fin l, (fderiv ℝ U x (EuclideanSpace.single a 1)) b *
        simonRawAngularFluxComponent A i x s (Q x) a b := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ =>
      congrArg (· * simonRawAngularFluxComponent A i x s (Q x) a b) (he b a).symm

end CoordinatePairing

namespace AnnularChartCover

variable (D : AnnularChartCover A)

private def classicalAngularDivergence (F : Fin d → Fin l → Vec l → ℝ) (x : Vec l) :
    Vec d :=
  WithLp.toLp 2 fun b => ∑ a : Fin l, fderiv ℝ (F b a) x (EuclideanSpace.single a 1)

private theorem classicalAngularDivergence_continuousOn
    (F : Fin d → Fin l → Vec l → ℝ) {O : Set (Vec l)} (hO : IsOpen O)
    (hF : ∀ b a, ContDiffOn ℝ 1 (F b a) O) :
    ContinuousOn (classicalAngularDivergence F) O := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro b
  apply continuousOn_finsetSum
  intro a _
  exact ((hF b a).continuousOn_fderiv_of_isOpen hO (by simp)).clm_apply continuousOn_const

/-- Classical angular integration by parts on the smooth partition of the reference link.
The cutoff is carried entirely by the test and the chart flux is differentiated only
where its coordinate representative is smooth. -/
private theorem integral_angularPairing_eq_neg_sum_classicalDivergence
    (W : SmoothNormalSection A → Γ → ℝ)
    (F : Fin D.count → Fin d → Fin l → Vec l → ℝ)
    (hF : ∀ j b a, ContDiffOn ℝ 1 (F j b a) (A.param (D.index j)).source)
    (hW : ∀ u j x, x ∈ ball (D.center j) (D.radius j) →
      Real.sqrt (linkChartMetric (A.param (D.index j)) x).det * W u (A.param (D.index j) x) =
        chartAngularTestPairing (D.index j) (F j) u x)
    (u : SmoothNormalSection A) :
    (∫ θ, W u θ ∂A.riemannianVolume) = -(∑ j, ∑ b, ∫ x in ball (D.center j) (D.radius j),
      D.angularAdjointPartition j (A.param (D.index j) x) *
        (u.val (A.param (D.index j) x)).val b *
        classicalAngularDivergence (F j) x b) := by
  have hc j : closedBall (D.center j) (D.radius j) ⊆ (A.param (D.index j)).source :=
    closedBall_subset_simonAngularSource D j
  rw [D.integral_angularPairing_eq_sum_localized W F
    (fun j b a => (hF j b a).continuousOn.mono (ball_subset_closedBall.trans (hc j))) hW u,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let U := ball (D.center j) (D.radius j)
  let e := A.param (D.index j)
  let w := D.localizedAngularTest j u
  choose φ hφ hφc hφU hφeq using fun b => D.exists_localizedAngularTest_coord j u b
  let dir (a : Fin l) := EuclideanSpace.single a (1 : ℝ)
  let g (b : Fin d) (x : Vec l) := ∑ a : Fin l, fderiv ℝ (φ b) x (dir a) * F j b a x
  have hi (b : Fin d) : IntegrableOn (g b) U := by
    have hg : ContinuousOn (g b) (closedBall (D.center j) (D.radius j)) := by
      apply continuousOn_finsetSum
      intro a _
      exact (((hφ b).continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.mul
        ((hF j b a).continuousOn.mono (hc j))
    exact (hg.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hpair : (∫ x in U, chartAngularTestPairing (D.index j) (F j) w x) =
      ∑ b, ∫ x in U, g b x := by
    rw [← integral_finsetSum _ (fun b _ => hi b)]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    apply Finset.sum_congr rfl
    intro b _
    change (∑ a, fderiv ℝ (fun y => (w.val (e y)).val b) x (dir a) * F j b a x) = g b x
    rw [← (hφeq b x hx).fderiv_eq]
  rw [hpair, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  let dF (a : Fin l) (x : Vec l) := fderiv ℝ (F j b a) x (dir a)
  have hdF (a : Fin l) : ContinuousOn (dF a) U :=
    (((hF j b a).continuousOn_fderiv_of_isOpen e.open_source (by simp)).clm_apply
      continuousOn_const).mono (ball_subset_closedBall.trans (hc j))
  have hl (a : Fin l) (x : Vec l) (hx : x ∈ U) :
      HasLineDerivAt ℝ (F j b a) (dF a x) x (dir a) :=
    (((hF j b a).contDiffAt (e.open_source.mem_nhds (hc j (ball_subset_closedBall hx)))).differentiableAt
      (by simp)).hasFDerivAt.hasLineDerivAt (dir a)
  have h := integral_smul_sum_lineDeriv_eq_neg_sum_of_tsupport_subset
    (μ := volume) (Ω := U) (s := U) Subset.rfl dir (F j b) dF (fun x => ∑ a, dF a x)
    (fun a => (hF j b a).continuousOn.mono (ball_subset_closedBall.trans (hc j))) hdF hl
    (fun _ _ => rfl) ((hφ b).of_le (by simp)) (hφc b) (hφU b)
  change (∫ x in U, φ b x * classicalAngularDivergence (F j) x b) = -(∫ x in U, g b x) at h
  have hn := congrArg Neg.neg h
  rw [neg_neg] at hn
  refine hn.symm.trans (congrArg Neg.neg ?_)
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  exact congrArg (· * classicalAngularDivergence (F j) x b) (hφeq b x hx).self_of_nhds

/-- A classical angular flux with compatible chart pairings has a continuous
normal adjoint, represented against all smooth normal tests. -/
theorem exists_normalAngularAdjoint_of_contDiffOn
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (W : SmoothNormalSection A → Γ → ℝ)
    (F : Fin D.count → Fin d → Fin l → Vec l → ℝ)
    (hF : ∀ j b a, ContDiffOn ℝ 1 (F j b a) (A.param (D.index j)).source)
    (hW : ∀ u j x, x ∈ ball (D.center j) (D.radius j) →
      Real.sqrt (linkChartMetric (A.param (D.index j)) x).det * W u (A.param (D.index j) x) =
        chartAngularTestPairing (D.index j) (F j) u x) :
    ∃ adj : C(Γ,Vec d), (∀ θ, adj θ ∈ sphericalNormalFiber Γ θ) ∧
      ∀ u : SmoothNormalSection A,
        (∫ θ, W u θ ∂A.riemannianVolume) = ∫ θ, ⟪adj θ,(u.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let ρ := D.angularAdjointPartition
  let g i := classicalAngularDivergence (F i)
  have hg (i : Fin D.count) : ContinuousOn (g i) (A.param (D.index i)).source :=
    classicalAngularDivergence_continuousOn (F i) (A.param (D.index i)).open_source (hF i)
  obtain ⟨V,_,hN,hVint⟩ := D.exists_normalDivergenceField hs (fun i => ρ i)
    (fun i => (ρ i).property.continuous) D.angularAdjointPartition_subordinate g hg
  refine ⟨-V, fun θ => (sphericalNormalFiber Γ θ).neg_mem (hN θ), ?_⟩
  intro u
  rw [D.integral_angularPairing_eq_neg_sum_classicalDivergence W F hF hW u]
  simp only [ContinuousMap.neg_apply, inner_neg_left, integral_neg, neg_inj]
  rw [hVint u]
  apply Finset.sum_congr rfl
  intro i _
  let e := A.param (D.index i)
  let K := closedBall (D.center i) (D.radius i)
  have hc : K ⊆ e.source := closedBall_subset_simonAngularSource D i
  have hη : Continuous (fun θ => (u.val θ).val) :=
    (SmoothNormalSection.contMDiff_ambient A u).continuous
  have hu := hη.comp_continuousOn (e.continuousOn.mono hc)
  have hρ := (ρ i).property.continuous.comp_continuousOn (e.continuousOn.mono hc)
  have hi (b : Fin d) : IntegrableOn (fun x => ρ i (e x) * (u.val (e x)).val b * (g i x) b)
      (ball (D.center i) (D.radius i)) := by
    have hj := ((hρ.mul ((EuclideanSpace.proj b).continuous.comp_continuousOn hu)).mul
      ((EuclideanSpace.proj b).continuous.comp_continuousOn ((hg i).mono hc))).integrableOn_compact
        (μ := volume) (isCompact_closedBall (D.center i) (D.radius i))
    exact hj.mono_set ball_subset_closedBall
  change (∑ b, ∫ x in ball (D.center i) (D.radius i), ρ i (e x) * (u.val (e x)).val b * (g i x) b) = _
  rw [← integral_finsetSum _ (fun b _ => hi b)]
  apply setIntegral_congr_fun measurableSet_ball
  intro x _
  simp only [PiLp.inner_apply, Real.inner_apply, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (mul_comm _ _)

end AnnularChartCover
end
end Schauder.Analyticity
