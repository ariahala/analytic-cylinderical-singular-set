import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessOverlapGeometry
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! # Embedding a small perturbation of the punctured model cone -/

namespace Schauder.Analyticity

open Set Filter Metric
open scoped Topology

variable {d n : ℕ} {Γ : Set (Vec d)} {S : Set (Point n)}

noncomputable section

/-- The model cone times the spine, in physical split coordinates. -/
def simonModelPoint (z : S × Γ) : Vec d × Vec n :=
  (z.1.val.1 • z.2.val,z.1.val.2)

/-- A transverse perturbation leaves the axial coordinate of the model unchanged. -/
def perturbedSimonCone (E : Point n → Γ → Vec d) (z : S × Γ) : Vec d × Vec n :=
  simonModelPoint z + (E z.1.val z.2,0)

private theorem dist_base_le_simonModelPoint (hunit : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hpos : ∀ p ∈ S, 0 < p.1) (z w : S × Γ) :
    dist z.1.val w.1.val ≤ dist (simonModelPoint z) (simonModelPoint w) := by
  have h := (conePoint_polar_dist_le hunit (hpos _ z.1.property).le (hpos _ w.1.property).le z.2 w.2).1
  change max (dist z.1.val.1 w.1.val.1) (dist z.1.val.2 w.1.val.2) ≤
    max (dist (z.1.val.1 • z.2.val) (w.1.val.1 • w.2.val)) (dist z.1.val.2 w.1.val.2)
  exact max_le_max_right _ h

/-- Relative to the ambient model cone, the distance distortion is bounded by
the base Lipschitz constant plus twice the angular Lipschitz constant of the
divided error. The estimate holds across different angular charts and radii. -/
theorem perturbedSimonCone_distortion (hunit : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hpos : ∀ p ∈ S, 0 < p.1) (E : Point n → Γ → Vec d) {L J : ℝ} (hL : 0 ≤ L) (hJ : 0 ≤ J)
    (hbase : ∀ p ∈ S, ∀ q ∈ S, ∀ θ, dist (E p θ) (E q θ) ≤ L*dist p q)
    (hangular : ∀ p ∈ S, ∀ θ ω, dist (E p θ) (E p ω) ≤ J*(p.1*dist θ ω))
    (z w : S × Γ) :
    |dist (perturbedSimonCone E z) (perturbedSimonCone E w) - dist (simonModelPoint z) (simonModelPoint w)| ≤
      (L+2*J)*dist (simonModelPoint z) (simonModelPoint w) := by
  let D := dist (simonModelPoint z) (simonModelPoint w)
  have hb := (hbase _ z.1.property _ w.1.property z.2).trans
    (mul_le_mul_of_nonneg_left (dist_base_le_simonModelPoint hunit hpos z w) hL)
  have hrad := (conePoint_polar_dist_le hunit (hpos _ z.1.property).le (hpos _ w.1.property).le z.2 w.2).2
  have hd : dist (z.1.val.1 • z.2.val) (w.1.val.1 • w.2.val) ≤ D := le_max_left _ _
  have ha := (hangular _ w.1.property z.2 w.2).trans
    (mul_le_mul_of_nonneg_left (hrad.trans (mul_le_mul_of_nonneg_left hd zero_le_two)) hJ)
  have he : dist (E z.1.val z.2) (E w.1.val w.2) ≤ (L+2*J)*D :=
    (dist_triangle _ (E w.1.val z.2) _).trans ((add_le_add hb ha).trans_eq (by dsimp [D]; ring))
  rw [dist_eq_norm,dist_eq_norm]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have hEq : (perturbedSimonCone E z-perturbedSimonCone E w)-(simonModelPoint z-simonModelPoint w) =
      (E z.1.val z.2-E w.1.val w.2,0) := by
    unfold perturbedSimonCone
    apply Prod.ext <;> change _ + _ - (_ + _) - (_ - _) = _ <;> abel
  rw [hEq,Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
  exact he

/-- A small relative distortion gives a topological embedding of the physical
parameters, including on domains that extend arbitrarily close to the spine. -/
theorem isEmbedding_of_simonModelDistortion (hunit : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hpos : ∀ p ∈ S, 0 < p.1) (F : S × Γ → Vec d × Vec n) {δ : ℝ} (hδ : δ ≤ 1/2)
    (h : ∀ z w, |dist (F z) (F w) - dist (simonModelPoint z) (simonModelPoint w)| ≤
      δ * dist (simonModelPoint z) (simonModelPoint w)) : Topology.IsEmbedding F := by
  have hpair (z w : S × Γ) : dist (simonModelPoint z) (simonModelPoint w) ≤ 2*dist (F z) (F w) ∧
      dist (F z) (F w) ≤ 2*dist (simonModelPoint z) (simonModelPoint w) := by
    have h' := (h z w).trans (mul_le_mul_of_nonneg_right hδ dist_nonneg)
    obtain ⟨h₁,h₂⟩ := abs_le.mp h'
    constructor <;> linarith only [h₁,h₂,dist_nonneg (x := simonModelPoint z) (y := simonModelPoint w)]
  have hM : Continuous (simonModelPoint (S := S) (Γ := Γ)) :=
    ((continuous_subtype_val.comp continuous_fst).fst.smul (continuous_subtype_val.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst).snd
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr (by
    intro ε hε
    obtain ⟨r,hr,hm⟩ := Metric.continuousAt_iff.mp (hM.continuousAt (x := x)) (ε/2) (half_pos hε)
    exact ⟨r,hr,fun _ hw => (hpair _ _).2.trans_lt (by linarith only [hm hw])⟩)
  have hInv (x z : S × Γ) : dist z x ≤ max 2 (4/x.1.val.1) * dist (F z) (F x) := by
    have hr := hpos _ x.1.property
    have hb := (dist_base_le_simonModelPoint hunit hpos z x).trans (hpair z x).1
    have hangle := (conePoint_polar_dist_le hunit (hpos _ z.1.property).le hr.le z.2 x.2).2
    have hm : dist (z.1.val.1 • z.2.val) (x.1.val.1 • x.2.val) ≤
        dist (simonModelPoint z) (simonModelPoint x) := le_max_left _ _
    have ha : dist z.2 x.2 ≤ (4/x.1.val.1)*dist (F z) (F x) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hr]
      linarith only [hangle,hm,(hpair z x).1]
    exact max_le (hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg))
      (ha.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  apply Topology.IsEmbedding.mk' F
  · intro x z he
    have hb := hInv z x
    rw [he,dist_self,mul_zero] at hb
    exact dist_le_zero.mp hb
  · intro x
    refine le_antisymm ?_ (hc.tendsto x).le_comap
    apply ((Metric.nhds_basis_ball.comap F).le_basis_iff Metric.nhds_basis_ball).2
    intro ε hε
    let K := max 2 (4/x.1.val.1)
    have hK : 0 < K := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
    refine ⟨ε/K,div_pos hε hK,fun z hz => (hInv x z).trans_lt ?_⟩
    exact (lt_div_iff₀' hK).mp hz

end

end Schauder.Analyticity
