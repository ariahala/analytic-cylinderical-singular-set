import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartTest
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder

/-! # Uniform Hölder bounds for weighted chart approximations -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal ContDiff Topology

private theorem exists_holderOnWith_and_norm_le_of_contDiffAt_on_compact {l : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set (Vec l)}
    (hK : IsCompact K) {α : ℝ≥0} (hα : α ≤ 1) {f : Vec l → E}
    (hf : ∀ p ∈ K, ContDiffAt ℝ 1 f p) :
    ∃ L B : ℝ≥0, HolderOnWith L α f K ∧ ∀ p ∈ K, ‖f p‖ ≤ B := by
  have hloc (p : Vec l) (hp : p ∈ K) : ∃ r > (0 : ℝ), ∃ L : ℝ≥0,
      HolderOnWith L α f (ball p r) := by
    obtain ⟨L, U, hU, hLip⟩ := (hf p hp).exists_lipschitzOnWith
    have hb : ∀ᶠ q in 𝓝 p, ‖f q‖ < ‖f p‖ + 1 :=
      (hf p hp).continuousAt.norm.tendsto.eventually_lt_const (lt_add_one _)
    obtain ⟨r, hr, hfit⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU hb)
    let B : ℝ≥0 := ‖f p‖₊ + 1
    have hB (q : Vec l) (hq : q ∈ ball p r) : ‖f q‖ ≤ B := by
      simpa only [B, NNReal.coe_add, NNReal.coe_one, coe_nnNorm] using (hfit hq).2.le
    exact ⟨r, hr, L + 2 * B, (hLip.mono (fun _ hq => (hfit hq).1)).holderOnWith_of_norm_le hB hα⟩
  obtain ⟨ε, hε, L, B, hL, hB⟩ := hK.exists_holderOnWith_thickening_and_norm_le hloc
  have hsub : K ⊆ thickening ε K := self_subset_thickening hε K
  exact ⟨L, B, hL.mono hsub, fun p hp => hB p (hsub hp)⟩

/-- Fixed chart changes, normal projection, and a partition weight preserve a
uniform Hölder bound for approximants coming from a whole Euclidean chart.
The weight is supported in the source chart and the output is measured on a
fixed compact piece of the target chart. All constants precede the approximant. -/
theorem exists_holderOnWith_and_norm_le_weighted_projected_chartApproximation
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i j : Fin A.count) {α : ℝ≥0} (hα : α ≤ 1)
    {K : Set (Vec l)} (hK : IsCompact K) (hKs : K ⊆ (A.param j).source)
    (ρ : Γ → ℝ) (hρ : ContDiffOn ℝ 1 (fun p => ρ (A.param j p)) (A.param j).source)
    (hρsupport : tsupport ρ ⊆ (A.param i).target) :
    ∃ B L : ℝ≥0, ∀ (g : Vec l → Vec d) (D : ℝ≥0),
      (∀ p, ‖g p‖ ≤ D) → HolderWith D α g →
      let u := fun p => ρ (A.param j p) • (sphericalNormalFiber Γ (A.param j p)).starProjection
        (g ((A.param i).symm (A.param j p)))
      (∀ p ∈ K, ‖u p‖ ≤ (↑(B * D) : ℝ)) ∧ HolderOnWith (L * D) α u K := by
  let x := A.param j
  let τ (p : Vec l) := (A.param i).symm (x p)
  let P (p : Vec l) := (sphericalNormalFiber Γ (x p)).starProjection
  let c (p : Vec l) := ρ (x p)
  let S : Set (Vec l) := K ∩ x ⁻¹' tsupport ρ
  have hS : IsCompact S := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    have hcon : Continuous (fun p : K => x p) :=
      continuousOn_iff_continuous_domRestrict.mp (x.continuousOn.mono hKs)
    have hcl : IsClosed {p : K | x p ∈ tsupport ρ} := (isClosed_tsupport ρ).preimage hcon
    have himage : Subtype.val '' {p : K | x p ∈ tsupport ρ} = S := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨q.property, hq⟩
      · rintro ⟨hp, hρp⟩
        exact ⟨⟨p, hp⟩, hρp, rfl⟩
    rw [← himage]
    exact hcl.isCompact.image continuous_subtype_val
  obtain ⟨Hτ, _, hτ, _⟩ := exists_holderOnWith_and_norm_le_of_contDiffAt_on_compact
    hS (α := 1) le_rfl (f := τ) fun p hp =>
      A.contDiffAt_transition (hKs hp.1) (hρsupport hp.2) 1
  obtain ⟨HP, _, hP, _⟩ := exists_holderOnWith_and_norm_le_of_contDiffAt_on_compact
    hS hα (f := P) fun p hp => A.contDiffAt_sphericalNormalProjection hsphere (hKs hp.1) 1
  obtain ⟨Hc, Bc, hc, hBc⟩ := exists_holderOnWith_and_norm_le_of_contDiffAt_on_compact
    hK hα (f := c) fun p hp => hρ.contDiffAt (x.open_source.mem_nhds (hKs hp))
  let H := HP + Hτ ^ (α : ℝ)
  refine ⟨Bc, Bc * H + Hc, fun g D hDb hg => ?_⟩
  let W (p : Vec l) := P p (g (τ p))
  have hW (p : Vec l) : ‖W p‖ ≤ D :=
    ((sphericalNormalFiber Γ (x p)).norm_starProjection_apply_le _).trans (hDb _)
  refine ⟨fun p hp => ?_, ?_⟩
  · change ‖c p • W p‖ ≤ _
    rw [norm_smul, NNReal.coe_mul]
    exact mul_le_mul (hBc p hp) (hW p) (norm_nonneg _) Bc.coe_nonneg
  · have hComp : HolderOnWith (D * Hτ ^ (α : ℝ)) α (g ∘ τ) S := by
      simpa only [mul_one] using (hg.holderOnWith univ).comp hτ (fun _ _ => mem_univ _)
    have hWα : HolderOnWith (H * D) α W S := by
      refine HolderOnWith.of_dist_le fun p hp q hq => ?_
      let a := g (τ p)
      let b := g (τ q)
      have hab : ‖a - b‖ ≤ (↑(D * Hτ ^ (α : ℝ)) : ℝ) * dist p q ^ (α : ℝ) := by
        simpa only [a, b, Function.comp_apply, dist_eq_norm] using hComp.dist_le hp hq
      have hPdiff : ‖P p - P q‖ ≤ (HP : ℝ) * dist p q ^ (α : ℝ) := by
        simpa only [dist_eq_norm] using hP.dist_le hp hq
      have hsplit : P p a - P q b = P p (a - b) + (P p - P q) b := by
        simp only [map_sub, ContinuousLinearMap.sub_apply]
        abel
      rw [dist_eq_norm]
      change ‖P p a - P q b‖ ≤ _
      rw [hsplit]
      calc
        _ ≤ ‖P p (a - b)‖ + ‖(P p - P q) b‖ := norm_add_le _ _
        _ ≤ ‖a - b‖ + ‖P p - P q‖ * ‖b‖ :=
          add_le_add ((sphericalNormalFiber Γ (x p)).norm_starProjection_apply_le _)
            ((P p - P q).le_opNorm b)
        _ ≤ (↑(D * Hτ ^ (α : ℝ)) : ℝ) * dist p q ^ (α : ℝ) +
            ((HP : ℝ) * dist p q ^ (α : ℝ)) * D :=
          add_le_add hab (mul_le_mul hPdiff (hDb (τ q)) (norm_nonneg _) (by positivity))
        _ = _ := by
          simp only [H, NNReal.coe_mul, NNReal.coe_add]
          ring
    let s : Set K := {p | x p ∈ tsupport ρ}
    have hWαK : HolderOnWith (H * D) α (fun p : K => W p) s :=
      fun p hp q hq => hWα p ⟨p.property, hp⟩ q ⟨q.property, hq⟩
    have hWeight : HolderWith Hc α fun p : K => c p := hc.holderWith
    have hZ := hWeight.smul_of_eq_zero (Mf := D) hWαK
      (fun p => hBc p p.property) (fun p _ => hW p)
      (fun p hp => by
        change ρ (x p) = 0
        exact image_eq_zero_of_notMem_tsupport (show x p ∉ tsupport ρ from hp))
    have hFinal : Bc * (H * D) + D * Hc = (Bc * H + Hc) * D := by ring
    rw [hFinal] at hZ
    exact fun p hp q hq => hZ ⟨p, hp⟩ ⟨q, hq⟩

end Schauder.Analyticity
