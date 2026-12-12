import Schauder.Geometry.Sphere.Jacobi.HmAngularChartTrace
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

/-- For represented jets, the stored angular graph is the unweighted inverse-metric trace equation on the cells. -/
theorem has_hm_angular_image_iff_represented_chart_equation
    (P : LinkAtlas 2 hmSphere) {s : ℕ}
    (u : HmSobolev P (s + 2)) (v : HmSobolev P s)
    (U V : hmSphere → Vec 3)
    (hu : ∀ t : LinkJetIndex P (s + 2), ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (u.val t) p = hmWeightedJet P U t p)
    (hv : ∀ t : LinkJetIndex P s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v.val t) p = hmWeightedJet P V t p) :
    has_hm_angular_image P u v ↔
      ∀ i : Fin P.count, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        p ∈ P.integrationCell i →
          let x : Vec 2 → hmSphere := P.param i
          V (x p) = -(∑ I : Fin 2 → Fin 2,
            ((linkChartMetric x p)⁻¹ (I 0) (I 1)) • hmChartJet x U 2 p I) - U (x p) := by
  let tU (i : Fin P.count) : LinkJetIndex P (s + 2) :=
    ⟨⟨0, Nat.zero_lt_succ _⟩, i, Fin.elim0⟩
  let tV (i : Fin P.count) : LinkJetIndex P s :=
    ⟨⟨0, Nat.zero_lt_succ _⟩, i, Fin.elim0⟩
  have hs : 2 ≤ s + 2 := by omega
  let tD (i : Fin P.count) (a : Fin 3) : LinkJetIndex P (s + 2) :=
    ⟨⟨2, Nat.lt_succ_of_le hs⟩, i, fun _ => a⟩
  have hzero (r : ℕ) (W : hmSphere → Vec 3) (i : Fin P.count)
      {p : Vec 2} (hp : p ∈ P.integrationCell i) :
      hmWeightedJet P (s := r) W ⟨⟨0, Nat.zero_lt_succ r⟩, i, Fin.elim0⟩ p =
        Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • W (P.param i p) := by
    dsimp only [hmWeightedJet]
    rw [Set.indicator_of_mem hp]
    simp only [Fin.prod_univ_zero, one_smul, hmChartJet, Fintype.sum_unique]
  have hcell (i : Fin P.count) : ∀ᵐ p ∂(volume : Measure (Vec 2)),
      p ∈ P.integrationCell i →
        ((hmJetComponent P v.val 0 (Nat.zero_le _) i Fin.elim0) p =
          -(∑ a : Fin 3, (hmJetComponent P u.val 2 hs i (fun _ => a)) p) -
            (hmJetComponent P u.val 0 (Nat.zero_le _) i Fin.elim0) p ↔
          V (P.param i p) = -(∑ I : Fin 2 → Fin 2,
            (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
              hmChartJet (P.param i) U 2 p I) - U (P.param i p)) := by
    have hD := ae_all_iff.mpr (fun a : Fin 3 => hu (tD i a))
    filter_upwards [hu (tU i), hv (tV i), hD] with p hpU hpV hpD
    intro hp
    let w := Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det)
    let T : Vec 3 := ∑ I : Fin 2 → Fin 2,
      (linkChartMetric (P.param i) p)⁻¹ (I 0) (I 1) •
        hmChartJet (P.param i) U 2 p I
    have hw : 0 < w := P.chartJetWeight_pos hp.1
    have htrace : (∑ a : Fin 3, (u.val (tD i a)) p) = w • T := by
      calc
        _ = ∑ a : Fin 3, hmWeightedJet P U (tD i a) p :=
          Finset.sum_congr rfl (fun a _ => hpD a)
        _ = _ := P.sum_hmWeightedJet_two hs U hp
    change ((v.val (tV i)) p = -(∑ a : Fin 3, (u.val (tD i a)) p) -
      (u.val (tU i)) p ↔ _)
    rw [hpV, hpU, hzero s V i hp, hzero (s + 2) U i hp, htrace]
    change (w • V (P.param i p) = -(w • T) - w • U (P.param i p) ↔
      V (P.param i p) = -T - U (P.param i p))
    rw [← smul_neg, ← smul_sub]
    constructor
    · intro h
      simpa only [smul_smul, inv_mul_cancel₀ hw.ne', one_smul] using
        congrArg (fun z : Vec 3 => w⁻¹ • z) h
    · intro h
      exact congrArg (fun z : Vec 3 => w • z) h
  constructor
  · intro h i
    filter_upwards [hcell i, h i] with p hpiff hpgraph
    intro hp
    exact (hpiff hp).mp (hpgraph hp)
  · intro h i
    filter_upwards [hcell i, h i] with p hpiff hpchart
    intro hp
    exact (hpiff hp).mpr (hpchart hp)

end

end Schauder
