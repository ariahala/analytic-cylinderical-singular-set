import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighEulerMoments
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorIdentity
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighBaseCurrentPhysical
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationGeometricJet

/-! # The physical high Euler balance as a continuous function of the base two-jet -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff Topology

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {ι : Type*} [Fintype ι] {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false

private theorem normalized_divergence_of_moments {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Fin (n+1) → X → ℝ) (S : X → ℝ) (u : Point n → X) (p : Point n) (du : Fin (n+1) → X)
    (hu : DifferentiableAt ℝ u p) (hd : ∀ j, du j = p.1 • dirDeriv (coordDir n j) u p)
    (hc : ∀ j, DifferentiableAt ℝ (C j) (u p)) (m : ℕ) :
    (m : ℝ) * (C 0 ∘ u) p + p.1 * ∑ j, dirDeriv (coordDir n j) (C j ∘ u) p - S (u p) =
      simonScaledEulerFlux m C S (u p, du) := by
  rw [show du = fun j => p.1 • dirDeriv (coordDir n j) u p from funext hd]
  exact (simonScaledEulerFlux_eq_currentBalance m C S u hu hc).symm

/-- The normalized physical Euler balance, tested on a fixed smooth section,
depends continuously on the real chart jet and its weighted base derivatives.
The ball of definition is uniform over tests and positive base radii. -/
theorem HasSimonGaugeModelGeometry.exists_continuous_highPhysicalBalance
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hk : k = l+1) (hk₂ : 2 ≤ k)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) (ξ : ι → 𝒥) :
    ∃ δ > (0:ℝ), ∀ η : SmoothNormalSection A,
      ∃ Q : SimonFluxChartInputs D ι m × (Fin (n+1) → SimonFluxChartInputs D ι m) → ℝ,
        (∀ z, ‖z.1‖ < δ → ContinuousAt Q z) ∧
        ∀ (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
          (H : Point n → C(Γ,Vec d)) (u : Point n → SimonFluxChartInputs D ι m)
          (p : Point n) (du : Fin (n+1) → SimonFluxChartInputs D ι m),
          0 < p.1 → ‖u p‖ < δ → DifferentiableAt ℝ u p →
          (∀ j, du j = p.1 • dirDeriv (coordDir n j) u p) →
          (∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ (u q)
            (fun i x => simonTranslationCovariantTrialJet A a b H q (D.index i) x)) →
          simonPhysicalTestedBalance A D v hk a b H 0 0 (simonJacobiFixedField A η) p /
            p.1^(k-2) = Q (u p,du) := by
  classical
  obtain ⟨δ,hδ,hMoment⟩ := hg.exists_analytic_testedAreaMoment chart D hk hmin hint hm ξ
  refine ⟨δ,hδ,?_⟩
  intro η
  let X := SimonFluxChartInputs D ι m
  let wt (i : Fin D.count) := simonCovariantHeightTestJet (k := k) (n := n) A η (D.index i)
  let wb (j : Fin (n+1)) (i : Fin D.count) (x : Vec l) : 𝒥 :=
    simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight ((η.val (A.param (D.index i) x)).val))
  have htcont (i : Fin D.count) : ContinuousOn (wt i) (closedBall (D.center i) (D.radius i)) := by
    intro x hx
    have hsrc := closedBall_subset_simonAngularSource D i hx
    have hη := (η.property (D.index i) 1).contDiffAt ((A.param (D.index i)).open_source.mem_nhds hsrc)
    have hP := (A.contDiffAt_sphericalNormalProjection hs hsrc 1).continuousAt
    exact ((simonAreaDividedHeightSlot.continuous.continuousAt.comp hη.continuousAt).add
      (simonAreaAngularGradientSlot.continuous.continuousAt.comp
        (hP.clm_comp (hη.continuousAt_fderiv (by simp))))).continuousWithinAt
  have hbcont (j : Fin (n+1)) (i : Fin D.count) : ContinuousOn (wb j i) (closedBall (D.center i) (D.radius i)) := by
    intro x hx
    have hsrc := closedBall_subset_simonAngularSource D i hx
    have hη := (η.property (D.index i) 1).contDiffAt ((A.param (D.index i)).open_source.mem_nhds hsrc)
    exact (simonAreaBaseHeightGradientSlot.continuous.continuousAt.comp
      (((ContinuousLinearMap.smulRightL ℝ (Point n) (Vec d) (simonBaseCoordinate n j)).continuous.continuousAt).comp hη.continuousAt)).continuousWithinAt
  choose C hC hCrep using fun j => hMoment (wb j) (hbcont j)
  obtain ⟨S,hS,hSrep⟩ := hMoment wt htcont
  refine ⟨simonScaledEulerFlux (k-1) C S,?_,?_⟩
  · intro z hz
    have h (j : Fin (n+1)) := hC j z.1 (mem_ball_zero_iff.mpr hz)
    have hc (j : Fin (n+1)) : ContinuousAt (fun z' : X × (Fin (n+1) → X) =>
        fderiv ℝ (C j) z'.1 (z'.2 j)) z :=
      (((h j).contDiffAt (n := 1)).continuousAt_fderiv (by simp)).comp continuous_fst.continuousAt |>.clm_apply
        ((continuous_apply j).comp continuous_snd).continuousAt
    exact (((h 0).continuousAt.comp continuous_fst.continuousAt).const_smul ((k-1:ℕ):ℝ) |>.add
      (tendsto_finsetSum _ fun j _ => (hc j).tendsto)).sub
      ((hS z.1 (mem_ball_zero_iff.mpr hz)).continuousAt.comp continuous_fst.continuousAt)
  intro a b H u p du hp hsmall hu hdu hrep
  let eη := simonJacobiFixedField A η
  let coeff := simonPhysicalAmplitudeCoefficient A D v hk a b H 0 0 eη
  have hnear : ∀ᶠ q in 𝓝 p, ‖u q‖ < δ := hu.continuousAt.norm.eventually (gt_mem_nhds hsmall)
  have hbase (j : Fin (n+1)) : coeff j.succ =ᶠ[𝓝 p] fun q => q.1^l * C j (u q) := by
    filter_upwards [hnear,hrep] with q hq hqr
    rw [hCrep j _ _ hq hqr,Finset.mul_sum]
    unfold coeff simonPhysicalAmplitudeCoefficient
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_const_mul]
    apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
    intro x _
    rw [simonPhysicalAmplitudeChartCoefficient_height_succ_eq,show k-1=l by omega]
    rfl
  have hzero : coeff 0 p / p.1^(k-2) = S (u p) := by
    rw [hSrep _ _ hsmall hrep.self_of_nhds]
    unfold coeff simonPhysicalAmplitudeCoefficient
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_div]
    apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
    intro x hx
    exact simonPhysicalAmplitudeChartCoefficient_height_zero_eq_covariant hs v hk hk₂ a b H p hp
      (D.index i) (closedBall_subset_simonAngularSource D i (simonPrecompactAngularCell_subset_closedBall D i hx)) η
  have hc (j : Fin (n+1)) := (hC j _ (mem_ball_zero_iff.mpr hsmall)).differentiableAt
  have h := scaled_weighted_divergence_eq_radial_add hp (show 0 < l by omega) hk
    (fun j => coeff j.succ) (fun j => C j ∘ u) hbase (fun j => (hc j).comp p hu)
  change ((∑ j, dirDeriv (coordDir n j) (coeff j.succ) p) - coeff 0 p) / _ = _
  rw [sub_div,h,hzero,show k-1=l by omega]
  exact normalized_divergence_of_moments C S u p du hu hdu hc l

end
end Schauder.Analyticity
