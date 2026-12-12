import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionTensor
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotJets

/-! Addition and signed tangential differences of conical tensor witnesses. -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped InnerProductSpace

open private tensorValueCLM scalarJetCLM cellRestrict cellRestrict_eq_iff axialMixedCoefficient
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionTensor
open private dirDeriv_tangentialDiffQuot
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotOperators

noncomputable section

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private def AngularChartEquations (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs : 2 ≤ s) (q : LinkSobolev A s) (D : Fin (n + 1) → LinkSobolev A s)
    (Dr : LinkSobolev A s) (U : LinkTensorSobolev A 1 s)
    (M : PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : LinkTensorSobolev A 2 s) : Prop :=
  ∀ i : Fin A.count,
    let P := cellRestrict A i
    let T₁ := tensorValueCLM A 1 s i
    let T₂ := tensorValueCLM A 2 s i
    let J₁ := scalarJetCLM A (show 1 ≤ s by omega) i
    let J₂ := scalarJetCLM A hs i
    (∀ a, P (T₁ a U) = P (J₁ a q)) ∧
      (∀ j a, P (T₁ a (M j)) = P (J₁ a (D j) - axialMixedCoefficient j • J₁ a q)) ∧
      (∀ a, P (T₂ a H) = P (J₂ a q + T₂ a (metricLinkTensorCLM A hsphere s Dr)))

set_option maxHeartbeats 1000000 in
private theorem angularChartEquations_iff (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs : 2 ≤ s) (z q : Point n → LinkSobolev A s) (p : Point n)
    (U : LinkTensorSobolev A 1 s) (M : PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : LinkTensorSobolev A 2 s) :
    AngularChartEquations A hsphere hs (q p) (fun j => dirDeriv (coordDir n j) z p)
      (dirDeriv (radialDir n) z p) U M H ↔ has_cone_angular_blocks A hs z q p U M H := by
  let D (j : Fin (n + 1)) := dirDeriv (coordDir n j) z p
  let Dr := dirDeriv (radialDir n) z p
  let Lg := metricLinkTensorCLM A hsphere s
  have hU (i : Fin A.count) (a : Fin 1 → Fin d) :
      cellRestrict A i (tensorValueCLM A 1 s i a U) =
        cellRestrict A i (scalarJetCLM A (show 1 ≤ s by omega) i a (q p)) ↔
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        linkTensorValueComponent A U i a x = linkJetComponent A (q p) 1 (by omega) i a x :=
    cellRestrict_eq_iff A i _ _
  have hM (i : Fin A.count) (j : Fin (n + 1)) (a : Fin 1 → Fin d) :
      cellRestrict A i (tensorValueCLM A 1 s i a (M j)) =
        cellRestrict A i (scalarJetCLM A (show 1 ≤ s by omega) i a (D j) -
          axialMixedCoefficient j • scalarJetCLM A (show 1 ≤ s by omega) i a (q p)) ↔
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        linkTensorValueComponent A (M j) i a x = linkJetComponent A (D j) 1 (by omega) i a x -
          if j = 0 then linkJetComponent A (q p) 1 (by omega) i a x else 0 := by
    rw [cellRestrict_eq_iff]
    let J := scalarJetCLM A (show 1 ≤ s by omega) i a
    let b := axialMixedCoefficient j
    have hb : ∀ᵐ x ∂(volume : Measure (Vec l)), (J (D j) - b • J (q p)) x =
        J (D j) x - if j = 0 then J (q p) x else 0 := by
      filter_upwards [Lp.coeFn_sub (J (D j)) (b • J (q p)), Lp.coeFn_smul b (J (q p))]
        with x hsub hsmul
      change (J (D j) - b • J (q p)) x = J (D j) x - (b • J (q p)) x at hsub
      change (b • J (q p)) x = b • J (q p) x at hsmul
      rw [hsub, hsmul]
      by_cases hj : j = 0 <;> simp only [b, axialMixedCoefficient, hj, ite_true, ite_false,
        one_smul, zero_smul]
    apply Filter.eventually_congr
    filter_upwards [hb] with x hx
    change (x ∈ A.integrationCell i → tensorValueCLM A 1 s i a (M j) x =
      (J (D j) - b • J (q p)) x) ↔ _
    rw [hx]
    rfl
  have hH (i : Fin A.count) (a : Fin 2 → Fin d) :
      cellRestrict A i (tensorValueCLM A 2 s i a H) =
        cellRestrict A i (scalarJetCLM A hs i a (q p) + tensorValueCLM A 2 s i a (Lg Dr)) ↔
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        linkTensorValueComponent A H i a x = linkJetComponent A (q p) 2 hs i a x +
          ⟪(projectedTangentCoord (A.param i x) (a 0)).val,
            (projectedTangentCoord (A.param i x) (a 1)).val⟫_ℝ •
              linkJetComponent A Dr 0 (Nat.zero_le s) i Fin.elim0 x := by
    rw [cellRestrict_eq_iff]
    let J := scalarJetCLM A hs i a (q p)
    let T := tensorValueCLM A 2 s i a (Lg Dr)
    apply Filter.eventually_congr
    filter_upwards [Lp.coeFn_add J T, linkTensorValueComponent_metricLinkTensorCLM A hsphere Dr i a]
      with x hadd hmetric
    change (J + T) x = J x + T x at hadd
    constructor <;> intro he hx <;> have hm := hmetric hx
    · change T x = _ at hm
      have he' := he hx
      change tensorValueCLM A 2 s i a H x = (J + T) x at he'
      rw [hadd, hm] at he'
      exact he'
    · change T x = _ at hm
      change tensorValueCLM A 2 s i a H x = (J + T) x
      rw [hadd, hm]
      exact he hx
  constructor
  · intro h i
    obtain ⟨hu, hm, hh⟩ := h i
    filter_upwards [ae_all_iff.mpr (fun a => (hU i a).mp (hu a)),
      ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun a => (hM i j a).mp (hm j a))),
      ae_all_iff.mpr (fun a => (hH i a).mp (hh a))] with x hu' hm' hh'
    intro hx
    exact ⟨fun a => hu' a hx, fun j a => hm' j a hx, fun a => hh' a hx⟩
  · intro h i
    refine ⟨fun a => (hU i a).mpr ?_, fun j a => (hM i j a).mpr ?_, fun a => (hH i a).mpr ?_⟩
    · filter_upwards [h i] with x hx
      exact fun he => (hx he).1 a
    · filter_upwards [h i] with x hx
      exact fun he => (hx he).2.1 j a
    · filter_upwards [h i] with x hx
      exact fun he => (hx he).2.2 a

private theorem AngularChartEquations.add (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs : 2 ≤ s) {q q' : LinkSobolev A s} {D D' : Fin (n + 1) → LinkSobolev A s}
    {Dr Dr' : LinkSobolev A s} {U U' : LinkTensorSobolev A 1 s}
    {M M' : PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H H' : LinkTensorSobolev A 2 s}
    (h : AngularChartEquations A hsphere hs q D Dr U M H)
    (h' : AngularChartEquations A hsphere hs q' D' Dr' U' M' H') :
    AngularChartEquations A hsphere hs (q + q') (D + D') (Dr + Dr') (U + U') (M + M') (H + H') := by
  intro i
  obtain ⟨hu, hm, hh⟩ := h i
  obtain ⟨hu', hm', hh'⟩ := h' i
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [map_add, hu, hu']
  · intro j a
    simp only [Pi.add_apply, PiLp.add_apply, map_add, map_sub, map_smul] at hm hm' ⊢
    rw [hm, hm']
    simp only [smul_add]
    abel
  · intro a
    simp only [map_add] at hh hh' ⊢
    rw [hh, hh']
    abel

private theorem AngularChartEquations.smul_sub (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s) (c : ℝ)
    {q q' : LinkSobolev A s} {D D' : Fin (n + 1) → LinkSobolev A s}
    {Dr Dr' : LinkSobolev A s} {U U' : LinkTensorSobolev A 1 s}
    {M M' : PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H H' : LinkTensorSobolev A 2 s}
    (h : AngularChartEquations A hsphere hs q D Dr U M H)
    (h' : AngularChartEquations A hsphere hs q' D' Dr' U' M' H') :
    AngularChartEquations A hsphere hs (c • (q - q')) (c • (D - D')) (c • (Dr - Dr'))
      (c • (U - U')) (c • (M - M')) (c • (H - H')) := by
  intro i
  obtain ⟨hu, hm, hh⟩ := h i
  obtain ⟨hu', hm', hh'⟩ := h' i
  refine ⟨?_, ?_, ?_⟩
  · intro a
    simp only [map_smul, map_sub, hu, hu']
  · intro j a
    simp only [Pi.smul_apply, Pi.sub_apply, PiLp.smul_apply, PiLp.sub_apply, map_sub, map_smul] at hm hm' ⊢
    rw [hm, hm']
    module
  · intro a
    simp only [map_smul, map_sub, map_add] at hh hh' ⊢
    rw [hh, hh']
    module

private theorem dirDeriv_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : Point n → E} {p : Point n} (hu : DifferentiableAt ℝ u p)
    (hv : DifferentiableAt ℝ v p) (w : Point n) :
    dirDeriv w (u + v) p = dirDeriv w u p + dirDeriv w v p := by
  unfold dirDeriv
  rw [(hu.hasFDerivAt.add hv.hasFDerivAt).fderiv]
  rfl

/-- The angular witnesses of the sum are the sums of the supplied witnesses. -/
theorem has_cone_angular_blocks_add (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs : 2 ≤ s) {z z' q q' : Point n → LinkSobolev A s} {p : Point n}
    (hz : DifferentiableAt ℝ z p) (hz' : DifferentiableAt ℝ z' p)
    {U U' : LinkTensorSobolev A 1 s}
    {M M' : PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H H' : LinkTensorSobolev A 2 s}
    (h : has_cone_angular_blocks A hs z q p U M H)
    (h' : has_cone_angular_blocks A hs z' q' p U' M' H') :
    has_cone_angular_blocks A hs (z + z') (q + q') p (U + U') (M + M') (H + H') := by
  apply (angularChartEquations_iff A hsphere hs _ _ p _ _ _).mp
  have hD : (fun j => dirDeriv (coordDir n j) (z + z') p) =
      (fun j => dirDeriv (coordDir n j) z p) + (fun j => dirDeriv (coordDir n j) z' p) := by
    funext j
    exact dirDeriv_add hz hz' _
  rw [hD, dirDeriv_add hz hz']
  exact AngularChartEquations.add A hsphere hs
    ((angularChartEquations_iff A hsphere hs z q p U M H).mpr h)
    ((angularChartEquations_iff A hsphere hs z' q' p U' M' H').mpr h')

/-- A signed tangential difference transports all three exact angular witnesses. -/
theorem has_cone_angular_blocks_tangentialDiffQuot (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s) (t : ℝ) (v : Vec n)
    {z q : Point n → LinkSobolev A s} {p : Point n}
    (hz : DifferentiableAt ℝ z p) (hz' : DifferentiableAt ℝ z (spineRescale (t • v) 1 p))
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s}
    (h : has_cone_angular_blocks A hs z q p (U p) (M p) (H p))
    (h' : has_cone_angular_blocks A hs z q (spineRescale (t • v) 1 p)
      (U (spineRescale (t • v) 1 p)) (M (spineRescale (t • v) 1 p)) (H (spineRescale (t • v) 1 p))) :
    has_cone_angular_blocks A hs (tangentialDiffQuot t v z) (tangentialDiffQuot t v q) p
      (tangentialDiffQuot t v U p) (tangentialDiffQuot t v M p) (tangentialDiffQuot t v H p) := by
  apply (angularChartEquations_iff A hsphere hs _ _ p _ _ _).mp
  have hD : (fun j => dirDeriv (coordDir n j) (tangentialDiffQuot t v z) p) =
      t⁻¹ • ((fun j => dirDeriv (coordDir n j) z (spineRescale (t • v) 1 p)) -
        (fun j => dirDeriv (coordDir n j) z p)) := by
    funext j
    exact dirDeriv_tangentialDiffQuot t v _ hz hz'
  rw [hD, dirDeriv_tangentialDiffQuot t v _ hz hz']
  exact AngularChartEquations.smul_sub A hsphere hs t⁻¹
    ((angularChartEquations_iff A hsphere hs z q _ _ _ _).mpr h')
    ((angularChartEquations_iff A hsphere hs z q _ _ _ _).mpr h)

end

end Schauder.Analyticity
