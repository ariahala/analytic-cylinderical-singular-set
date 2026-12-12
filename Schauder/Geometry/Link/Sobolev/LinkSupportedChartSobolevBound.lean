import Schauder.Geometry.Link.Sobolev.LinkChartCutoffSobolevLower
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization

/-! # The angular Sobolev norm of a section supported in one chart -/

namespace Schauder

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem linkChartJet_eq_zero_on_open
    (x : Vec l → Γ) (u : NormalSection Γ) {U : Set (Vec l)} (hU : IsOpen U)
    (hu : ∀ p ∈ U, (u (x p)).val = 0) :
    ∀ j (p) (_ : p ∈ U) (I : Fin j → Fin l), linkChartJet x u j p I = 0 := by
  intro j
  induction j with
  | zero => exact fun p hp _ => hu p hp
  | succ j ih =>
    intro p hp I
    let J (b : Fin j) := I b.succ
    have he : (fun q => linkChartJet x u j q J) =ᶠ[𝓝 p] (0 : Vec l → Vec d) := by
      filter_upwards [hU.mem_nhds hp] with q hq
      exact ih q hq J
    have hd : chartPartial (I 0) (fun q => linkChartJet x u j q J) p = 0 := by
      unfold chartPartial
      rw [he.fderiv_eq, fderiv_zero]
      rfl
    have hd' : chartPartial (I 0) (fun q => linkChartJet x u j q (fun b => I b.succ)) p = 0 := hd
    simp [linkChartJet, hd', ih p hp]

/-- A compactly supported normal section has its global angular Sobolev norm
controlled by a single Schwartz representative on the supporting chart. -/
theorem LinkAtlas.exists_norm_sq_smoothLinkSobolev_le_of_supported_schwartz_chart
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (s : ℕ)
    {K : Set (Vec l)} (hK : IsCompact K) (hsource : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (z : 𝓢(Vec l, ComplexVec d)),
      (∀ θ ∉ A.param i '' K, (u.val θ).val = 0) →
      (∀ p ∈ K, (⇑z : Vec l → ComplexVec d) =ᶠ[𝓝 p]
        fun q => euclideanOfReal (u.val (A.param i q)).val) →
      ‖smoothLinkSobolev A hsphere s u‖ ^ 2 ≤
        C * ‖SchwartzMap.toBesselPotentialSpaceCLM (s : ℝ) 2 z‖ ^ 2 := by
  obtain ⟨C, hC, hlocal⟩ :=
    A.exists_weighted_frame_energy_le_schwartz_chart_norm hsphere i s hK hsource
  refine ⟨C, hC, ?_⟩
  intro u z hu hz
  let v := smoothLinkSobolev A hsphere s u
  obtain ⟨F, _, hF, hnorm⟩ :=
    A.exists_norm_sq_smoothLinkJet_eq_lintegral_riemannianVolume hsphere u v.val
      (ae_smoothLinkSobolev A hsphere u)
  let S := A.param i '' K
  have hS : IsClosed S := (hK.image_of_continuousOn ((A.param i).continuousOn.mono hsource)).isClosed
  have hvanish (j : Fin (s + 1)) (a : Fin j.val → Fin d) (θ : Γ) (hθ : θ ∉ S) :
      F j a θ = 0 := by
    obtain ⟨b, hb⟩ := A.covers θ
    let e := A.param b
    let U := e.source ∩ e ⁻¹' Sᶜ
    have hU : IsOpen U := e.isOpen_inter_preimage hS.isOpen_compl
    have hp : e.symm θ ∈ U := ⟨e.map_target hb,
      by simpa only [mem_preimage, mem_compl_iff, e.right_inv hb] using hθ⟩
    have hzero := linkChartJet_eq_zero_on_open e u.val hU (fun q hq => hu (e q) hq.2)
    rw [← e.right_inv hb, hF j a b (e.symm θ) hp.1]
    change linkFrameJet e u.val j.val a (e.symm θ) = 0
    simp [linkFrameJet, hzero j.val (e.symm θ) hp]
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (sq_nonneg _))).mp
  have henergy := hlocal u z hK.measurableSet Subset.rfl hz
  change ENNReal.ofReal (‖v.val‖ ^ 2) ≤ _
  rw [hnorm]
  refine le_trans (le_of_eq ?_) henergy
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  let f (θ : Γ) := ENNReal.ofReal (‖F j a θ‖ ^ 2)
  have hf : Function.support f ⊆ S := by
    intro θ hθ
    by_contra hθS
    exact hθ (by simp [f, hvanish j a θ hθS])
  calc
    (∫⁻ θ, f θ ∂A.riemannianVolume) = ∫⁻ θ in S, f θ ∂A.riemannianVolume :=
      (setLIntegral_eq_of_support_subset hf).symm
    _ = _ := by
      rw [A.setLIntegral_riemannianVolume_param_image hK.measurableSet hsource]
      apply setLIntegral_congr_fun hK.measurableSet
      intro p hp
      dsimp only [f]
      rw [hF j a i p (hsource hp), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

end
end Schauder
