import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularRescaling
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData

/-! # Changing the origin and scale on overlapping physical base balls -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {n d : ℕ} {B : Type*} [NormedAddCommGroup B]

/-- On overlapping physical balls the two annular radii are comparable and the
change of spine center is small in units of the receiving radius. -/
theorem annularOverlap_scale_and_spine {p c c' : Point n} (hρ' : 0 < c'.1)
    (hp : p ∈ ball c (c.1/8)) (hp' : p ∈ ball c' (c'.1/8)) :
    7/9 < c.1/c'.1 ∧ c.1/c'.1 < 9/7 ∧ ‖c.2-c'.2‖ < (2/7)*c'.1 := by
  have h := (dist_triangle c p c').trans_lt
    (add_lt_add (dist_comm p c ▸ mem_ball.mp hp) (mem_ball.mp hp'))
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt,dist_eq_norm] at h
  have hlow : (7/9)*c'.1 < c.1 := by linarith only [h.1.1]
  have hhigh : c.1 < (9/7)*c'.1 := by linarith only [h.1.2]
  exact ⟨(lt_div_iff₀ hρ').mpr hlow,(div_lt_iff₀ hρ').mpr hhigh, by linarith only [h.2,hhigh]⟩

/-- Express a solved transverse center and link label from one annular frame
in the units and origin of another. -/
noncomputable def annularTransitionTrial (Φ : Vec n → Vec d) (c c' : Point n) (g : Vec d × B) :
    Vec d × B :=
  (c'.1⁻¹ • (Φ c.2 - Φ c'.2) + (c.1/c'.1) • g.1, g.2)

omit [NormedAddCommGroup B] in
/-- The transported trial gives exactly the same center in physical units. -/
theorem annularTransitionTrial_center (Φ : Vec n → Vec d) (c c' : Point n) (hρ' : c'.1 ≠ 0)
    (g : Vec d × B) :
    Φ c'.2 + c'.1 • (annularTransitionTrial Φ c c' g).1 = Φ c.2 + c.1 • g.1 := by
  change Φ c'.2 + c'.1 • (c'.1⁻¹ • _ + (c.1/c'.1) • g.1) = _
  rw [smul_add,smul_smul,smul_smul,mul_inv_cancel₀ hρ',one_smul,
    show c'.1 * (c.1/c'.1) = c.1 by field_simp]
  abel

/-- A small source gauge stays strictly inside the receiving trial ball.
The displacement of the two reference spine points is controlled by the tilt. -/
theorem annularTransitionTrial_mem_ball {Φ : Vec n → Vec d} {c c' p : Point n}
    {R : ℝ} (hR : 0 < R) (hρ' : 0 < c'.1)
    (hp : p ∈ ball c (c.1/8)) (hp' : p ∈ ball c' (c'.1/8))
    (hΦ : ‖Φ c.2-Φ c'.2‖ ≤ (R/2)*‖c.2-c'.2‖)
    {g : Vec d × B} (hg : ‖g‖ ≤ R/8) :
    annularTransitionTrial Φ c c' g ∈ ball 0 R := by
  obtain ⟨hlo,hhi,hy⟩ := annularOverlap_scale_and_spine hρ' hp hp'
  have hratio : 0 ≤ c.1/c'.1 := le_trans (by norm_num) hlo.le
  have hshift : ‖c'.1⁻¹ • (Φ c.2 - Φ c'.2)‖ ≤ R/7 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ'.le)]
    calc
      _ ≤ c'.1⁻¹ * ((R/2)*((2/7)*c'.1)) :=
        mul_le_mul_of_nonneg_left (hΦ.trans (mul_le_mul_of_nonneg_left hy.le (by positivity)))
          (inv_nonneg.mpr hρ'.le)
      _ = R/7 := by field_simp
  have hscaled : ‖(c.1/c'.1) • g.1‖ ≤ (9/7)*(R/8) := by
    rw [norm_smul,Real.norm_of_nonneg hratio]
    exact mul_le_mul hhi.le ((norm_fst_le g).trans hg) (norm_nonneg _) (by norm_num)
  rw [mem_ball_zero_iff,Prod.norm_def,max_lt_iff]
  exact ⟨(norm_add_le ..).trans_lt (by linarith only [hshift,hscaled,hR]),
    ((norm_snd_le g).trans hg).trans_lt (by linarith only [hR])⟩

/-- The Simon tilt bound supplies the displacement estimate needed to change
trial frames at two spine centers. -/
theorem SimonData.annularTransitionTrial_mem_ball {l k : ℕ} {Γ : Set (Vec d)}
    {A : LinkAtlas l Γ} {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
    {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {σ τ K ε : ℝ} {bounds : ℕ → ℝ → ℝ}
    (hs : SimonData chart M Φ b σ τ K ε bounds) {c c' p : Point n}
    (hy : c.2 ∈ ball 0 (2*τ)) (hy' : c'.2 ∈ ball 0 (2*τ))
    {R : ℝ} (hR : 0 < R) (hsmall : K*ε ≤ R/2) (hρ' : 0 < c'.1)
    (hp : p ∈ ball c (c.1/8)) (hp' : p ∈ ball c' (c'.1/8))
    {g : Vec d × B} (hg : ‖g‖ ≤ R/8) :
    annularTransitionTrial Φ c c' g ∈ ball 0 R := by
  apply Schauder.Analyticity.annularTransitionTrial_mem_ball hR hρ' hp hp' _ hg
  exact (convex_ball (0 : Vec n) (2*τ)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hs.graph_c1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num))
    (fun z hz => (hs.tilt_bound z hz).trans hsmall) hy' hy

end Schauder.Analyticity
