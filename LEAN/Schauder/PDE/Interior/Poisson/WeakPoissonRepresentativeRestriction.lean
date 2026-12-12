import Schauder.Basic

namespace Schauder

open MeasureTheory Set Filter
open scoped BigOperators ContDiff Topology

/-- A continuous function bounded almost everywhere on an open set is
pointwise bounded there. -/
theorem norm_le_of_ae_norm_le_on_open {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] {s : Set (Vec d)} (hs : IsOpen s)
    {u : Vec d → F} (hu : ContinuousOn u s) {M : ℝ}
    (hM : ∀ᵐ x ∂volume.restrict s, ‖u x‖ ≤ M) :
    ∀ x ∈ s, ‖u x‖ ≤ M := by
  let A : Set (Vec d) := {x ∈ s | M < ‖u x‖}
  have hA : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hn : s ∈ 𝓝 x := hs.mem_nhds hx.1
    have hcont : ContinuousAt (fun z => ‖u z‖) x := (hu.continuousAt hn).norm
    filter_upwards [hn, hcont.eventually (Ioi_mem_nhds hx.2)] with z hz hMz using ⟨hz, hMz⟩
  have hnull : volume A = 0 := by
    have h : (volume.restrict s) {x | M < ‖u x‖} = 0 := by
      simpa only [not_le] using ae_iff.mp hM
    rw [Measure.restrict_apply' hs.measurableSet] at h
    change volume (s ∩ {x | M < ‖u x‖}) = 0
    rwa [inter_comm]
  intro x hx
  by_contra! h
  exact (ne_of_gt (hA.measure_pos volume ⟨x, hx, h⟩)) hnull

/-- The weak Poisson equation restricts to a smaller open set and passes
to a solution equal almost everywhere on that set. -/
theorem weakPoisson_restrict_of_ae_eq {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {s t : Set (Vec d)} (ht : MeasurableSet t) (hst : s ⊆ t)
    {v u f : Vec d → F} (heq : v =ᵐ[volume.restrict s] u)
    (hweak : ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ t →
      let e (j : Fin d) : Vec d := EuclideanSpace.single j 1
      (∫ x in t, (∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (e j) (e j)) • u x) =
        ∫ x in t, φ x • f x) :
    ∀ φ : Vec d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ s →
      let e (j : Fin d) : Vec d := EuclideanSpace.single j 1
      (∫ x in s, (∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (e j) (e j)) • v x) =
        ∫ x in s, φ x • f x := by
  intro φ hφ hφc hφs e
  let L (x : Vec d) := ∑ j : Fin d, fderiv ℝ (fderiv ℝ φ) x (e j) (e j)
  have hL (x : Vec d) (hx : x ∉ s) : L x = 0 := by
    have h₂ : fderiv ℝ (fderiv ℝ φ) x = 0 :=
      fderiv_of_notMem_tsupport ℝ (fun h => hx (hφs (tsupport_fderiv_subset ℝ h)))
    simp only [L, h₂, zero_apply, Finset.sum_const_zero]
  have hφoff (x : Vec d) (hx : x ∉ s) : φ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))
  have H := hweak φ hφ hφc (hφs.trans hst)
  change (∫ x in t, L x • u x) = ∫ x in t, φ x • f x at H
  calc
    (∫ x in s, L x • v x) = ∫ x in s, L x • u x :=
      integral_congr_ae (heq.mono fun x h => congrArg (fun z : F => L x • z) h)
    _ = ∫ x in t, L x • u x :=
      (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ht hst
        (fun x hx => by simp only [hL x hx.2, zero_smul])).symm
    _ = ∫ x in t, φ x • f x := H
    _ = ∫ x in s, φ x • f x :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ht hst
        (fun x hx => by simp only [hφoff x hx.2, zero_smul])

end Schauder
