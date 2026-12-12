import Schauder.PDE.Radial.Cutoff.FlatRadialLogCutoffLaplacian
import Schauder.PDE.Radial.Cutoff.RadialLogCutoffLaplacianProd
import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators

/-- The flat logarithmic cutoff Laplacian has an inverse-logarithmic `L¹`
bound on the unit ball. -/
theorem integrableOn_and_integral_norm_le_flatRadialLogCutoff_laplacian
    (k n : ℕ) (hk : 2 ≤ k) (_hn : 1 ≤ n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let P : Vec (k + n) → Vec k :=
        Prod.fst ∘ (EuclideanSpace.finAddEquivProd : Vec (k + n) ≃L[ℝ] Vec k × Vec n)
      let χ : Vec (k + n) → ℝ := fun x => radialLogCutoff L ‖P x‖
      let F : Vec (k + n) → ℝ := fun x =>
        ∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ χ) x
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      IntegrableOn F (Metric.ball (0 : Vec (k + n)) 1) ∧
        (∫ x in Metric.ball (0 : Vec (k + n)) 1, ‖F x‖) ≤ C / L := by
  let A : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
  let B := Metric.ball (0 : Vec (k + n)) 1
  let S := A.symm ⁻¹' B
  let D := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
  obtain ⟨hvol, hnorm⟩ :
      MeasurePreserving A ∧
        ∀ x, ‖x‖ ^ 2 = ‖(A x).1‖ ^ 2 + ‖(A x).2‖ ^ 2 :=
    finAddEquivProd_volume_and_norm k n
  have hS : MeasurableSet S :=
    A.symm.continuous.measurable Metric.isOpen_ball.measurableSet
  have hpre : A ⁻¹' S = B := by
    ext x
    change A.symm (A x) ∈ B ↔ x ∈ B
    rw [A.symm_apply_apply]
  have hSD : S ⊆ D := by
    intro p hp
    let x := A.symm p
    have hx : ‖x‖ < 1 := by
      have hxB : x ∈ B := hp
      simpa only [B, Metric.mem_ball, dist_zero_right] using hxB
    have hsq : ‖x‖ ^ 2 < 1 := by
      have hprod := mul_pos (sub_pos.mpr hx) (show 0 < 1 + ‖x‖ by positivity)
      nlinarith only [hprod]
    have hsplit : ‖x‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
      have hAx : A x = p := A.apply_symm_apply p
      simpa only [hAx] using hnorm x
    have hlt (r : ℝ) (hr : r ^ 2 ≤ ‖x‖ ^ 2) : r < 1 := by
      by_contra! h
      have hprod := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r + 1 by linarith only [h])
      nlinarith only [hprod, hr, hsq]
    change p.1 ∈ Metric.ball (0 : Vec k) 1 ∧ p.2 ∈ Metric.ball (0 : Vec n) 1
    simp only [Metric.mem_ball, dist_zero_right]
    exact ⟨hlt _ (by rw [hsplit]; exact le_add_of_nonneg_right (sq_nonneg _)),
      hlt _ (by rw [hsplit]; exact le_add_of_nonneg_left (sq_nonneg _))⟩
  have hEmb : MeasurableEmbedding A :=
    A.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmap : MeasurePreserving A (volume.restrict B) (volume.restrict S) := by
    refine ⟨hvol.measurable, ?_⟩
    apply Measure.ext
    intro t ht
    rw [Measure.map_apply hvol.measurable ht,
      Measure.restrict_apply (hvol.measurable ht), Measure.restrict_apply ht,
      ← hpre, ← Set.preimage_inter, ← Measure.map_apply hvol.measurable (ht.inter hS),
      hvol.map_eq]
  obtain ⟨C, hC, hbound⟩ := integrableOn_radialLogCutoff_laplacian_prod_and_bound k n hk
  refine ⟨C, hC, ?_⟩
  intro L hL P χ F
  let E : Vec k × Vec n → ℝ := fun p =>
    if p.1 = 0 then 0 else
      deriv (deriv (radialLogCutoff L)) ‖p.1‖ +
        ((k : ℝ) - 1) / ‖p.1‖ * deriv (radialLogCutoff L) ‖p.1‖
  obtain ⟨hED, hb⟩ : IntegrableOn E D ∧ (∫ p in D, |E p|) ≤ C / L := hbound L hL
  let e := EuclideanSpace.basisFun (Fin (k + n)) ℝ
  have he (i : Fin (k + n)) : e i = EuclideanSpace.single i 1 := by
    first | rfl | simp only [e, EuclideanSpace.basisFun_apply]
  have hF : F = E ∘ A := by
    funext x
    have htrace :
        (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ χ) x (e i) (e i)) = E (A x) :=
      sum_secondFDeriv_flatRadialLogCutoff k n L (lt_of_lt_of_le zero_lt_one hL) x
    simpa only [F, Function.comp_apply, he] using htrace
  change IntegrableOn F B ∧ (∫ x in B, ‖F x‖) ≤ C / L
  rw [hF]
  refine ⟨(hmap.integrable_comp_emb hEmb).2 (hED.mono_set hSD), ?_⟩
  have hEDnorm : IntegrableOn (fun p => ‖E p‖) D := hED.norm
  calc
    (∫ x in B, ‖(E ∘ A) x‖) = ∫ p in S, ‖E p‖ :=
      hmap.integral_comp hEmb (fun p => ‖E p‖)
    _ ≤ ∫ p in D, ‖E p‖ :=
      setIntegral_mono_set hEDnorm (Filter.Eventually.of_forall fun p => norm_nonneg (E p))
        (Filter.Eventually.of_forall fun _ hp => hSD hp)
    _ ≤ C / L := by simpa only [Real.norm_eq_abs] using hb

end Schauder
