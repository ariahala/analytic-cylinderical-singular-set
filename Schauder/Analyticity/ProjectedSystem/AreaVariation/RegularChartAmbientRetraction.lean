import Schauder.Analyticity.Foundations.ModelCone.RegularImageOpen

/-! # Smooth local ambient coordinates along an embedded regular chart -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff Topology

variable {N D : ℕ} {S : Set (Vec D)}

/-- On an ambient neighborhood of every regular chart point, the inverse
chart coordinates extend smoothly off the support. -/
theorem exists_smooth_ambient_chartCoordinates (e : OpenPartialHomeomorph (Vec N) S)
    (hsm : ContDiffOn ℝ ∞ (fun a => (e a).val) e.source) {p : Vec N} (hp : p ∈ e.source)
    (hi : Function.Injective (fderiv ℝ (fun a => (e a).val) p)) :
    ∃ R : Vec D → Vec N, ∃ U ∈ 𝓝 (e p).val, IsOpen U ∧ MapsTo R U e.source ∧
      ContDiffOn ℝ ∞ R U ∧ ∀ x ∈ e.source, (e x).val ∈ U → R (e x).val = x := by
  let F := fun a => (e a).val
  let A := fderiv ℝ F p
  obtain ⟨L, hL⟩ : A.HasLeftInverse :=
    ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional hi
  let f := L ∘ F
  have hF : ContDiffAt ℝ ∞ F p := hsm.contDiffAt (e.open_source.mem_nhds hp)
  have hf (z) (hz : z ∈ e.source) : ContDiffAt ℝ ∞ f z :=
    L.contDiff.contDiffAt.comp z (hsm.contDiffAt (e.open_source.mem_nhds hz))
  have hid : L.comp A = (ContinuousLinearEquiv.refl ℝ (Vec N)).toContinuousLinearMap :=
    ContinuousLinearMap.ext hL
  have hId : HasStrictFDerivAt f (ContinuousLinearEquiv.refl ℝ (Vec N)).toContinuousLinearMap p := by
    rw [← hid]
    exact L.hasStrictFDerivAt.comp p (hF.hasStrictFDerivAt_fderiv (by simp))
  let k := hId.toOpenPartialHomeomorph f
  have hk : p ∈ k.source := hId.mem_toOpenPartialHomeomorph_source
  have ht : L (F p) ∈ k.target := k.map_source hk
  let R := k.symm ∘ L
  have hR : Tendsto R (𝓝 (F p)) (𝓝 p) := (k.tendsto_symm hk).comp L.continuous.continuousAt
  have hInv : ∀ᶠ z in 𝓝 p, (fderiv ℝ f z).IsInvertible := by
    have h0 : (fderiv ℝ f p).IsInvertible :=
      ⟨ContinuousLinearEquiv.refl ℝ (Vec N),hId.hasFDerivAt.fderiv.symm⟩
    exact (hf p hp).continuousAt_fderiv (by simp) h0.eventually_nhds
  have hmap : map F (𝓝 p) = 𝓝[S] (F p) := by
    change map (Subtype.val ∘ e) (𝓝 p) = _
    rw [← Filter.map_map, e.map_nhds_eq hp, map_nhds_subtype_val]
  have hcoord : ∀ᶠ y in 𝓝[S] (F p), ∀ a ∈ e.source, F a = y → R y = a := by
    rw [← hmap]
    change ∀ᶠ t in 𝓝 p, ∀ a ∈ e.source, F a = F t → R (F t) = a
    filter_upwards [e.open_source.mem_nhds hp, k.open_source.mem_nhds hk] with t he hk'
    intro a ha hat
    have hat' : a = t := e.injOn ha he (Subtype.ext hat)
    subst a
    exact k.left_inv hk'
  have hnear : ∀ᶠ y in 𝓝 (F p), R y ∈ e.source ∧ ContDiffAt ℝ ∞ R y ∧
      ∀ a ∈ e.source, F a = y → R y = a := by
    filter_upwards [hR (e.open_source.mem_nhds hp), hR hInv,
      L.continuous.continuousAt (k.open_target.mem_nhds ht),
      eventually_nhdsWithin_iff.mp hcoord] with y hy hinv hyt heq
    refine ⟨hy, ?_, fun a ha hay => heq (hay ▸ (e a).property) a ha hay⟩
    obtain ⟨B,hB⟩ := hinv
    have hdiff : HasFDerivAt k B.toContinuousLinearMap (k.symm (L y)) := by
      rw [hB]
      exact ((hf _ hy).differentiableAt (by simp)).hasFDerivAt
    exact (k.contDiffAt_symm hyt hdiff (hf _ hy)).comp y L.contDiff.contDiffAt
  obtain ⟨U,hUsub,hUo,hUmem⟩ := mem_nhds_iff.mp hnear
  exact ⟨R,U,hUo.mem_nhds hUmem,hUo,fun _ hy => (hUsub hy).1,
    fun _ hy => (hUsub hy).2.1.contDiffWithinAt,fun a ha hy => (hUsub hy).2.2 a ha rfl⟩

end Schauder.Analyticity
