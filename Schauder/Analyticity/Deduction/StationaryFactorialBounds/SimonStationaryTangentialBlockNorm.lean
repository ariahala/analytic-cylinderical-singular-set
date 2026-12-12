import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialBlocks
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationNorms

/-! # Norm control for the canonical angular fields of a weak trial -/

namespace Schauder.Analyticity
open Set
open scoped ENNReal NNReal
noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private def normDominated {X E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (f : X → E) (g : X → F) : Prop :=
  (∀ x, ‖f x‖ ≤ ‖g x‖) ∧ ∀ x y, ‖f x - f y‖ ≤ ‖g x - g y‖

private theorem normDominated_self {X E : Type*} [NormedAddCommGroup E] (f : X → E) :
    normDominated f f := ⟨fun _ => le_rfl,fun _ _ => le_rfl⟩

private theorem normDominated_rep {X : Type*} {b : ℕ} (f : X → LinkTensorSobolev A b s) :
    normDominated (fun x => stationaryTensorRep A b s (f x)) f := by
  have h (u : LinkTensorSobolev A b s) : ‖stationaryTensorRep A b s u‖ ≤ ‖u‖ :=
    ((stationaryTensorRep A b s).le_of_opNorm_le (stationaryTensorRep_norm_le A b s) u).trans_eq (one_mul _)
  exact ⟨fun x => h _, fun x y => by rw [← map_sub]; exact h _⟩

private theorem norm_toLp_pair_mono {E F G H : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
    {e : E} {f : F} {g : G} {h : H} (he : ‖e‖ ≤ ‖g‖) (hf : ‖f‖ ≤ ‖h‖) :
    ‖WithLp.toLp 2 (e,f)‖ ≤ ‖WithLp.toLp 2 (g,h)‖ := by
  rw [WithLp.prod_norm_eq_add (by norm_num : 0 < (2:ℝ≥0∞).toReal),
      WithLp.prod_norm_eq_add (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  exact Real.rpow_le_rpow (by positivity)
    (add_le_add (Real.rpow_le_rpow (norm_nonneg _) he ENNReal.toReal_nonneg)
      (Real.rpow_le_rpow (norm_nonneg _) hf ENNReal.toReal_nonneg)) (by positivity)

private theorem normDominated_pair {X E F G H : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] [NormedAddCommGroup H]
    {e : X → E} {f : X → F} {g : X → G} {h : X → H}
    (he : normDominated e g) (hf : normDominated f h) :
    normDominated (fun x => WithLp.toLp 2 (e x,f x)) (fun x => WithLp.toLp 2 (g x,h x)) :=
  ⟨fun x => norm_toLp_pair_mono (he.1 x) (hf.1 x),
   fun x y => norm_toLp_pair_mono (he.2 x y) (hf.2 x y)⟩

private theorem norm_toLp_row_mono {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedAddCommGroup F] (f : ι → E) (g : ι → F)
    (h : ∀ i, ‖f i‖ ≤ ‖g i‖) :
    ‖(WithLp.toLp 2 f : PiLp 2 (fun _ : ι => E))‖ ≤ ‖(WithLp.toLp 2 g : PiLp 2 (fun _ : ι => F))‖ := by
  rw [PiLp.norm_eq_sum (by norm_num : 0 < (2:ℝ≥0∞).toReal),
      PiLp.norm_eq_sum (by norm_num : 0 < (2:ℝ≥0∞).toReal)]
  exact Real.rpow_le_rpow (by positivity)
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (h i) ENNReal.toReal_nonneg) (by positivity)

private theorem normDominated_rows {X ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : X → PiLp 2 (fun _ : ι => E)} {g : X → PiLp 2 (fun _ : ι => F)}
    (h : ∀ i, normDominated (fun x => f x i) (fun x => g x i)) : normDominated f g :=
  ⟨fun x => norm_toLp_row_mono _ _ (fun i => (h i).1 x),
   fun x y => norm_toLp_row_mono _ _ (fun i => (h i).2 x y)⟩

private theorem cylHolder_le_of_normDominated {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (α : ℝ≥0) (R : ℝ) {f : Point n → E} {g : Point n → F} (h : normDominated f g) :
    cylHolder α R f ≤ cylHolder α R g := by
  unfold cylHolder cylSup
  apply add_le_add
  · exact iSup_mono fun p => ENNReal.ofReal_le_ofReal (h.1 p)
  · exact iSup_mono fun p => iSup_mono fun q => iSup_mono fun _ =>
      ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (h.2 p q)
        (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))

/-- Pointwise choice of angular fields with the same order-zero values can be made
consistently on all radii and never increases the eight-term solution norm. -/
theorem cylMinimalXOn_stationaryTensorRep_le (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ)
    (z : Point n → LinkSobolev A s) (a : Point n → Vec d) (b : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s) :
    cylMinimalXOn A k α 1 (cylinder n R) z a b (fun p => stationaryTensorRep A 1 s (U p))
      (fun p => WithLp.toLp 2 (fun j => stationaryTensorRep A 1 s (M p j)))
      (fun p => stationaryTensorRep A 2 s (H p)) ≤
      cylMinimalXOn A k α 1 (cylinder n R) z a b U M H := by
  unfold cylMinimalXOn
  simp only [cylScaledHolderOn_one_cylinder]
  have hm : normDominated (fun p => (WithLp.toLp 2 (fun j => stationaryTensorRep A 1 s (M p j)) :
      PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))) M :=
    normDominated_rows fun j => normDominated_rep (fun p => M p j)
  have h₁ := cylHolder_le_of_normDominated α R
    (normDominated_pair (normDominated_self (cylGradient z)) (normDominated_rep U))
  have h₂ := cylHolder_le_of_normDominated α R (normDominated_pair (normDominated_self (weightedHessian z))
    (normDominated_pair hm (normDominated_pair hm (normDominated_rep H))))
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add le_rfl h₁) h₂) le_rfl) le_rfl) le_rfl) le_rfl) le_rfl

end
end Schauder.Analyticity
