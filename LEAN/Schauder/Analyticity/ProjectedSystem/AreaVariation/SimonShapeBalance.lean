import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.WeakCoordinateDivergence
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonShapeCurrent
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalBaseTest
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularIntegral

/-! # Weak and classical balance laws for an arbitrary smooth shape direction -/

namespace Schauder.Analyticity

open Metric Set Filter MeasureTheory
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}



set_option maxHeartbeats 1100000
set_option cleanup.letToHave false

private theorem continuous_simonBaseTestJet {φ : Point n → ℝ} (hφ : ContDiff ℝ ∞ φ) (a : Fin ((n+1)+1)) :
    Continuous (simonBaseTestJet φ a) := by
  induction a using Fin.cases with
  | zero => exact hφ.continuous
  | succ j => exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- Angularly integrated fluxes and sources are smooth throughout the
positive-radius base, including across boundaries of the disjoint link cells. -/
theorem contDiffOn_weightedShapeCoefficient (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (W : Point n → Γ → Vec (d+n))
    (hW : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun u : Point n × Vec l => W u.1 (A.param i u.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (a : Fin ((n+1)+1)) : ContDiffOn ℝ ∞ (P.weightedShapeCoefficient D hk W a)
      (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) := by
  apply ContDiffOn.sum
  intro i _
  exact contDiffOn_integral_simonPrecompactAngularCell D i (isOpen_Ioo.prod isOpen_ball)
    (P.contDiffOn_shapeCoefficient E hk p₀ W (D.index i) (hW _) a)

/-- Testing stationarity against a scalar multiple of a smooth, moving
physical field yields its zeroth-order source and its integrated base flux. -/
theorem weightedShapeCoefficient_weak (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B K : Set (Point n)} (hB : IsOpen B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hsub : K ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (W : Point n → Γ → Vec (d+n))
    (hW : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun u : Point n × Vec l => W u.1 (A.param i u.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    (∫ p in B, ∑ a, simonBaseTestJet φ a p * P.weightedShapeCoefficient D hk W a p) = 0 := by
  let T := simonEuclideanChartCoords n hk
  let G i a := P.shapeCoefficient hk W (D.index i) a
  let u := simonBaseTestJet φ
  let V := fun i => simonEuclideanVelocity A hk i (fun p θ => φ p • W p θ)
  let g (i : Fin D.count) (z : Point n × Vec l) := ∑ a, u a z.1 * G i a z
  have hint (i a) : IntegrableOn (fun z : Point n × Vec l => u a z.1 * G i a z)
      (B ×ˢ simonPrecompactAngularCell D i) := by
    apply integrableOn_simonPrecompactAngularCell D i hBK hK
    exact ((continuous_simonBaseTestJet hφ a).comp continuous_fst).continuousOn.mul
      ((P.contDiffOn_shapeCoefficient E hk p₀ W (D.index i) (hW _) a).continuousOn.mono
        (prod_mono hsub Subset.rfl))
  have hcell (i : Fin D.count) :
      (∫ z in simonPrecompactIntegrationCell D hk B i,
        fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk (D.index i)) z) (fderiv ℝ (V (D.index i)) z)) =
      ∫ z in B ×ˢ simonPrecompactAngularCell D i, g i z := by
    calc
      _ = ∫ z in T ⁻¹' (B ×ˢ simonPrecompactAngularCell D i), g i (T z) := by
        apply setIntegral_congr_fun (measurableSet_simonPrecompactIntegrationCell D hk hB.measurableSet i)
        intro z hz
        let x := (D.index i)
        have hsrc : z ∈ simonEuclideanChartSource A n τ hk x := ⟨hsub (hBK hz.1),hz.2.1.1⟩
        obtain ⟨_,ho,_,_,_,_⟩ := E.euclideanSupportChart_properties hk p₀ x
        have hvel : ContDiffOn ℝ ∞ (simonEuclideanVelocity A hk x W) (simonEuclideanChartSource A n τ hk x) :=
          (hW x).comp T.contDiff.contDiffOn (fun _ ht => ht)
        have hd := fderiv_simonBaseTest_smul hk (simonEuclideanVelocity A hk x W) φ z
          (hφ.differentiable (by simp) _) ((hvel.contDiffAt (ho.mem_nhds hsrc)).differentiableAt (by simp))
        change fderiv ℝ regularChartJacobian _ (fderiv ℝ (fun z => φ (T z).1 • simonEuclideanVelocity A hk x W z) z) = _
        rw [hd, map_sum]
        simp only [map_smul, smul_eq_mul, g, u, G, shapeCoefficient, x, T, ContinuousLinearEquiv.symm_apply_apply]
      _ = _ := (volumePreserving_simonEuclideanChartCoords n hk).setIntegral_preimage_emb
        T.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ _
  have heq := sum_setIntegral_product_eq_setIntegral_angularCurrent (μ := volume) (ν := volume)
    B (simonPrecompactAngularCell D) u G hint
  exact heq.symm.trans ((Finset.sum_congr rfl fun i _ => hcell i).symm.trans
    (E.precompactBaseTestVariations_sum_eq_zero hM hk p₀ hB (hBK.trans hsub) W hW φ hφ hc hs))

/-- In every smooth physical direction the divergence of the weighted flux
equals the weighted source, pointwise on the entire positive-radius base. -/
theorem divergence_weightedShapeCoefficient (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    (W : Point n → Γ → Vec (d+n))
    (hW : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun u : Point n × Vec l => W u.1 (A.param i u.2))
      ((Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ×ˢ (A.param i).source))
    (p : SimonAnnularCenter n τ) :
    ∑ j : Fin (n+1), dirDeriv (coordDir n j) (P.weightedShapeCoefficient D hk W j.succ) p.val =
      P.weightedShapeCoefficient D hk W 0 p.val := by
  let U := Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds p.property)
  let B := ball p.val (r/2)
  let K := closedBall p.val (r/2)
  have hsub : K ⊆ U := (closedBall_subset_ball (by linarith : r/2 < r)).trans hrU
  let c := P.weightedShapeCoefficient D hk W
  have hsm := E.contDiffOn_weightedShapeCoefficient hk p₀ W hW
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  apply sum_directionalDerivative_eq_of_weak_divergence (coordDir n) (Ω := B) isOpen_ball
    (fun j => c j.succ) (fun j => ((hsm j.succ).of_le (by simp)).mono (ball_subset_closedBall.trans hsub))
    (c 0) ((hsm 0).continuousOn.mono (ball_subset_closedBall.trans hsub)) _ p.val (mem_ball_self (by positivity))
  intro φ hφ hc hs
  have he := E.weightedShapeCoefficient_weak hM hk p₀ (B := B) isOpen_ball ball_subset_closedBall
    (isCompact_closedBall _ _) hsub W hW φ hφ hc hs
  have hint (a : Fin ((n+1)+1)) : IntegrableOn (fun z => simonBaseTestJet φ a z * c a z) B :=
    (((continuous_simonBaseTestJet hφ a).continuousOn.mul ((hsm a).continuousOn.mono hsub)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  let g (a : Fin ((n+1)+1)) (z : Point n) := simonBaseTestJet φ a z * c a z
  have htotal : (∫ z in B, g 0 z + ∑ j : Fin (n+1), g j.succ z) = 0 := by
    refine (setIntegral_congr_fun isOpen_ball.measurableSet fun z _ => ?_).trans he
    exact (Fin.sum_univ_succ (fun a => g a z)).symm
  have hgrad : IntegrableOn (fun z => ∑ j : Fin (n+1), g j.succ z) B := by
    exact integrable_finsetSum Finset.univ (f := fun j : Fin (n+1) => g j.succ) (fun j _ => hint j.succ)
  rw [integral_add (hint 0) hgrad] at htotal
  change (∫ z in B, ∑ j : Fin (n+1), g j.succ z) = -(∫ z in B, g 0 z)
  linarith

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
