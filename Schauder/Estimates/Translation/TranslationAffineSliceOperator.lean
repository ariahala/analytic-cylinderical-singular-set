import Schauder.Basic

namespace Schauder

open Filter
open scoped Topology

private theorem affine_slice_derivs {n d : ℕ} (z : Point n → Vec d)
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) {p : Point n}
    (hp : p ∈ cylinder n 1) (v : Point n) :
    dirDeriv v z p = deriv (fun t : ℝ => z (p + t • v)) 0 ∧
      dirDeriv v (dirDeriv v z) p =
        deriv (deriv (fun t : ℝ => z (p + t • v))) 0 := by
  have hOpen : IsOpen (cylinder n 1) :=
    isOpen_Ioo.prod Metric.isOpen_ball
  let γ : ℝ → Point n := fun t => p + t • v
  have hγ_zero : γ 0 = p := by
    simp only [γ, zero_smul, add_zero]
  have hγ (t : ℝ) : HasDerivAt γ v t := by
    have hγ_eq : ((fun _ : ℝ => p) + (fun s : ℝ => id s • v)) = γ := by
      funext s
      rfl
    simpa only [hγ_eq, one_smul, zero_add] using
      (hasDerivAt_const t p).add ((hasDerivAt_id t).smul_const v)
  have hchain (u : Point n → Vec d) (t : ℝ)
      (hu : DifferentiableAt ℝ u (γ t)) :
      HasDerivAt (fun s : ℝ => u (γ s)) (dirDeriv v u (γ t)) t :=
    hu.hasFDerivAt.comp_hasDerivAt t (hγ t)
  have hp_zero : γ 0 ∈ cylinder n 1 := by
    rw [hγ_zero]
    exact hp
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ cylinder n 1 :=
    (hγ 0).continuousAt (hOpen.mem_nhds hp_zero)
  have hzDiff (q : Point n) (hq : q ∈ cylinder n 1) :
      DifferentiableAt ℝ z q :=
    (hz.contDiffAt (hOpen.mem_nhds hq)).differentiableAt (by simp)
  have hfirst := (hchain z 0 (hzDiff (γ 0) hp_zero)).deriv
  have hnearDeriv :
      deriv (fun t : ℝ => z (γ t)) =ᶠ[𝓝 (0 : ℝ)]
        fun t => dirDeriv v z (γ t) := by
    filter_upwards [hnear] with t ht
    exact (hchain z t (hzDiff (γ t) ht)).deriv
  have hfderiv : ContDiffOn ℝ 1 (fderiv ℝ z) (cylinder n 1) :=
    hz.fderiv_of_isOpen hOpen (by exact le_rfl)
  have hv : ContDiffAt ℝ 1 (fun _ : Point n => v) p := contDiffAt_const
  have hfield : ContDiffAt ℝ 1 (dirDeriv v z) p :=
    (hfderiv.contDiffAt (hOpen.mem_nhds hp)).clm_apply hv
  have hfield_zero : DifferentiableAt ℝ (dirDeriv v z) (γ 0) := by
    rw [hγ_zero]
    exact hfield.differentiableAt (by simp)
  have hsecond := (hchain (dirDeriv v z) 0 hfield_zero).deriv
  constructor
  · simpa only [hγ_zero] using hfirst.symm
  · calc
      dirDeriv v (dirDeriv v z) p =
          deriv (fun t : ℝ => dirDeriv v z (γ t)) 0 := by
            simpa only [hγ_zero] using hsecond.symm
      _ = deriv (deriv (fun t : ℝ => z (γ t))) 0 :=
        hnearDeriv.deriv_eq.symm

/-- The translation operator is the sum of the radial and tangential affine
slice second derivatives, plus the radial drift term. -/
theorem translationOp_eq_affine_slice_derivs (k n d : ℕ) (z : Point n → Vec d)
    (hz : ContDiffOn ℝ 2 z (cylinder n 1)) (p : Point n)
    (hp : p ∈ cylinder n 1) :
    translationOp k z p =
      deriv (deriv (fun t : ℝ => z (p + t • radialDir n))) 0 +
        (∑ i : Fin n, deriv (deriv (fun t : ℝ => z (p + t • tangentDir i))) 0) +
        (((k : ℝ) - 1) / p.1) • deriv (fun t : ℝ => z (p + t • radialDir n)) 0 := by
  have hfirst (v : Point n) := (affine_slice_derivs z hz hp v).1
  have hsecond (v : Point n) := (affine_slice_derivs z hz hp v).2
  simp only [translationOp, hsecond, hfirst]
  exact add_right_comm _ _ _

end Schauder
