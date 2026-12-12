import Schauder.Geometry.Sphere.Jacobi.HmRepresentedAngularChartEquation
import Schauder.Geometry.Sphere.LowModes.HmShiftedWeightedRotation

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

theorem has_hm_angular_image_rotate_of_represented (P : LinkAtlas 2 hmSphere)
    {s : ℕ} {u uR : HmSobolev P (s + 2)} {v vR : HmSobolev P s}
    {U V : hmSphere → Vec 3}
    (hUtan : ∀ θ : hmSphere, ⟪U θ, θ.val⟫_ℝ = 0)
    (hUsmooth : ∀ (i : Fin P.count) (a : ℕ),
      ContDiffOn ℝ a (fun p => U ((P.param i) p)) (P.param i).source)
    (hu : ∀ t : LinkJetIndex P (s + 2), ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (u.val t) p = hmWeightedJet P U t p)
    (hv : ∀ t : LinkJetIndex P s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v.val t) p = hmWeightedJet P V t p)
    (huR : ∀ t : LinkJetIndex P (s + 2), ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (uR.val t) p = hmWeightedJet P (fun θ => hmRotationMode (U θ) θ) t p)
    (hvR : ∀ t : LinkJetIndex P s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (vR.val t) p = hmWeightedJet P (fun θ => hmRotationMode (V θ) θ) t p)
    (hgraph : has_hm_angular_image P u v) :
    has_hm_angular_image P uR vR := by
  let rotate (W : hmSphere → Vec 3) (θ : hmSphere) := hmRotationMode (W θ) θ
  have hchart :=
    (has_hm_angular_image_iff_represented_chart_equation P u v U V hu hv).mp hgraph
  apply (has_hm_angular_image_iff_represented_chart_equation P uR vR
    (rotate U) (rotate V) huR hvR).mpr
  intro i
  filter_upwards [hchart i] with p hpchart
  intro hp
  let θ : hmSphere := P.param i p
  let R : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := fun c => hmRotationMode c θ
      map_add' := by
        intro c d
        ext j
        fin_cases j <;> simp [hmRotationMode, PiLp.add_apply] <;> ring
      map_smul' := by
        intro a c
        ext j
        fin_cases j <;> simp [hmRotationMode, PiLp.smul_apply, smul_eq_mul] <;> ring }
  let w := Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det)
  let T (W : hmSphere → Vec 3) : Vec 3 :=
    ∑ I : Fin 2 → Fin 2,
      (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
        hmChartJet (P.param i) W 2 p I
  let S (W : hmSphere → Vec 3) : Vec 3 :=
    ∑ a : Fin 3, hmWeightedJet P (s := 2) W ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p
  let Z (W : hmSphere → Vec 3) : Vec 3 :=
    hmWeightedJet P (s := 2) W ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p
  have hS (W : hmSphere → Vec 3) : S W = w • T W :=
    P.sum_hmWeightedJet_two (s := 2) (le_refl 2) W hp
  have hZ (W : hmSphere → Vec 3) : Z W = w • W θ := by
    dsimp only [Z, hmWeightedJet]
    rw [Set.indicator_of_mem hp]
    -- The frame product is empty, and the sum has only the empty tuple.
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul, hmChartJet,
      Fintype.sum_unique] <;> rfl
  -- The trace lemma uses `c × θ`, exactly the convention of `R`.
  have hweighted : -S (rotate U) - Z (rotate U) = R (-S U - Z U) :=
    P.hmShiftedWeightedTrace_rotate U hUtan i p hp
  have hscaled :
      w • (-T (rotate U) - rotate U θ) = w • R (-T U - U θ) := by
    simpa only [hS, hZ, ← smul_neg, ← smul_sub, map_smul] using hweighted
  have hw : 0 < w := P.chartJetWeight_pos hp.1
  have hrotate : -T (rotate U) - rotate U θ = R (-T U - U θ) := by
    simpa only [smul_smul, inv_mul_cancel₀ hw.ne', one_smul] using
      congrArg (fun z : Vec 3 => w⁻¹ • z) hscaled
  have hsource : V θ = -T U - U θ := hpchart hp
  change R (V θ) = -T (rotate U) - rotate U θ
  exact (congrArg (fun c : Vec 3 => R c) hsource).trans hrotate.symm

end Schauder
