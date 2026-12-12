import Schauder.Estimates.Translation.Trace.ScaledTraceProfileUniformSupport
import Schauder.Estimates.Translation.Trace.TraceMollifierDerivativeBounds
import Schauder.Estimates.Translation.Trace.TraceMollifierSmooth

namespace Schauder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

open Set Filter MeasureTheory
open scoped Convolution NNReal Topology

private theorem hasFDerivAt_scaledTraceProfile_convolution
    {n : ℕ} (j : ℕ) {ψ : Vec n → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) R)
    {F : Vec n → E} (hF : Continuous F) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (y : Vec n) :
    let L := (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] E →L[ℝ] E).flip
    let K := fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2
    let D := fun t : Vec n => (L (F t)).comp (fderiv ℝ K (r, y - t))
    HasFDerivAt (fun q : ℝ × Vec n => ∫ t : Vec n,
      K (q.1, q.2 - t) • F t) (∫ t, D t) (r, y) ∧ Integrable D := by
  let L := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] E →L[ℝ] E).flip
  let K := fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2
  let D := fun t : Vec n => (L (F t)).comp (fderiv ℝ K (r, y - t))
  change HasFDerivAt (fun q : ℝ × Vec n => ∫ t : Vec n,
    K (q.1, q.2 - t) • F t) (∫ t, D t) (r, y) ∧ Integrable D
  let s := Ioo (r / 2) ((r + 1) / 2)
  let k := Metric.closedBall (0 : Vec n) R
  let S := s ×ˢ (univ : Set (Vec n))
  have hs : IsOpen s := isOpen_Ioo
  have hk : IsCompact k := isCompact_closedBall _ _
  have hrmem : r ∈ s := ⟨by linarith, by linarith⟩
  have hs_sub : s ⊆ Ioo (0 : ℝ) 1 := by
    intro ρ hρ
    exact ⟨(half_pos hr).trans hρ.1, hρ.2.trans (by linarith)⟩
  obtain ⟨hsmooth, hsupp_uniform⟩ :=
    scaledTraceProfile_smooth_uniform_support j hψ hR hsupp
  have hSsub : S ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Vec n)) := by
    intro q hq
    exact ⟨hs_sub hq.1, hq.2⟩
  have hKS : ContDiffOn ℝ 1 K S :=
    (hsmooth.mono hSsub).of_le (by simp)
  have hzero (ρ : ℝ) (x : Vec n) (hρ : ρ ∈ s) (hx : x ∉ k) :
      scaledTraceProfile j ψ ρ x = 0 :=
    hsupp_uniform ρ x (hs_sub hρ) hx
  have hFloc : LocallyIntegrable F (volume : Measure (Vec n)) := hF.locallyIntegrable
  constructor
  · exact hasFDerivAt_convolution_right_with_param L (μ := volume)
      (g := scaledTraceProfile j ψ) hs hk hzero hFloc hKS (r, y) hrmem
  · have hS : IsOpen S := hs.prod isOpen_univ
    have hDwithin : ContinuousOn (fderivWithin ℝ K S) S :=
      hKS.continuousOn_fderivWithin hS.uniqueDiffOn le_rfl
    have hDc : ContinuousOn (fderiv ℝ K) S := by
      refine hDwithin.congr ?_
      intro q hq
      exact (fderivWithin_of_mem_nhds (hS.mem_nhds hq)).symm
    have hshift : Continuous (fun t : Vec n => (r, y - t)) :=
      continuous_const.prodMk (continuous_const.sub continuous_id)
    have hshift_mem : MapsTo (fun t : Vec n => (r, y - t)) univ S :=
      fun _ _ => ⟨hrmem, mem_univ _⟩
    have hkernel : Continuous (fun t : Vec n => fderiv ℝ K (r, y - t)) :=
      continuousOn_univ.mp (hDc.comp hshift.continuousOn hshift_mem)
    have hleft : Continuous (fun t : Vec n => L (F t)) :=
      L.continuous.comp hF
    have hcont : Continuous D := by
      dsimp only [D]
      exact hleft.clm_comp hkernel
    let C := (fun p : Vec n × Vec n => p.1 - p.2) ''
      (Metric.closedBall y 1 ×ˢ k)
    have hC : IsCompact C :=
      ((isCompact_closedBall y 1).prod hk).image (continuous_fst.sub continuous_snd)
    have hDzero (t : Vec n) (ht : t ∉ C) : D t = 0 := by
      have harg : y - t ∉ k := by
        intro htmem
        apply ht
        exact ⟨(y, y - t), ⟨Metric.mem_closedBall_self (by norm_num), htmem⟩,
          sub_sub_cancel y t⟩
      have hopen : IsOpen (s ×ˢ kᶜ) := hs.prod hk.isClosed.isOpen_compl
      have hmem : (r, y - t) ∈ s ×ˢ kᶜ := ⟨hrmem, harg⟩
      have hnhds : s ×ˢ kᶜ ∈ 𝓝 (r, y - t) := hopen.mem_nhds hmem
      have heq : K =ᶠ[𝓝 (r, y - t)] (fun _ : ℝ × Vec n => (0 : ℝ)) := by
        filter_upwards [hnhds] with q hq
        exact hzero q.1 q.2 hq.1 hq.2
      have hfd : fderiv ℝ K (r, y - t) = 0 := by
        rw [heq.fderiv_eq]
        change fderiv ℝ (Function.const (ℝ × Vec n) (0 : ℝ)) (r, y - t) = 0
        simp only [fderiv_const, Pi.zero_apply]
      simp only [D, hfd, ContinuousLinearMap.comp_zero]
    have hsupport : Function.support D ⊆ C := by
      intro t ht
      by_contra hout
      exact (Function.mem_support.mp ht) (hDzero t hout)
    have hcompact : HasCompactSupport D := by
      change IsCompact (closure (Function.support D))
      exact hC.of_isClosed_subset isClosed_closure (closure_minimal hsupport hC.isClosed)
    exact hcont.integrable_of_hasCompactSupport hcompact

/-- The joint derivative of a scaled-profile convolution is the convolution
with the joint derivative of the profile, evaluated in the same direction.
The pointwise kernel derivative is given by `fderiv_scaledTraceProfile_apply`. -/
theorem fderiv_scaledTraceProfile_convolution_apply
    {n : ℕ} (j : ℕ) {ψ : Vec n → ℝ} (hψ : ContDiff ℝ (↑(⊤ : ENat)) ψ)
    {R : ℝ} (hR : 0 ≤ R) (hsupp : tsupport ψ ⊆ Metric.closedBall (0 : Vec n) R)
    {H α : ℝ≥0} (hα : 0 < α) {F : Vec n → E} (hF : HolderWith H α F)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (y : Vec n) (a : ℝ) (w : Vec n) :
    fderiv ℝ (fun q : ℝ × Vec n =>
        ∫ t : Vec n, scaledTraceProfile j ψ q.1 (q.2 - t) • F t) (r, y) (a, w) =
      ∫ t : Vec n,
        (fderiv ℝ (fun q : ℝ × Vec n => scaledTraceProfile j ψ q.1 q.2)
          (r, y - t) (a, w)) • F t := by
  have hFcont : Continuous F := by
    first
    | exact hF.continuous hα
    | exact hF.continuous hα.ne'
  obtain ⟨hderiv, hint⟩ :=
    hasFDerivAt_scaledTraceProfile_convolution j hψ hR hsupp hFcont hr hr₁ y
  exact (congrArg (fun A : (ℝ × Vec n) →L[ℝ] E => A (a, w)) hderiv.fderiv).trans
    (ContinuousLinearMap.integral_apply hint (a, w))

end Schauder
