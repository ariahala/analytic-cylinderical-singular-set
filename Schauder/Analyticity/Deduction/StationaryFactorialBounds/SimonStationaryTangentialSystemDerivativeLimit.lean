import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighElliptic
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPhysicalDerivativeLimit
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationSourceDerivative

/-! # Closed angular Jacobi graph and convergence of the two radial operators -/

namespace Schauder.Analyticity

open Filter Set
open scoped Topology

set_option maxHeartbeats 1800000
set_option maxRecDepth 2000

variable {l d n s : ℕ} {Γ : Set (Vec d)}

open private isClosed_jacobi_pair from Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationJacobiCLM

/-- At order at least two the full Jacobi graph can be tested at the lower
order. Elliptic regularity supplies the two additional Sobolev derivatives. -/
theorem exists_jacobiLift_iff (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs₂ : 2 ≤ s) (q f : LinkSobolev A s) :
    (∃ u : LinkSobolev A (s+2), agrees_at_lower_order A (Nat.le_add_right s 2) u q ∧
      has_jacobi_value A 0 (by omega : 2 ≤ s+2) u f) ↔ has_jacobi_value A 0 hs₂ q f := by
  let L := lowerLinkSobolevCLM A (Nat.le_add_right s 2)
  have hJ (u : LinkSobolev A (s+2)) :
      has_jacobi_value A 0 (by omega : 2 ≤ s+2) u f ↔ has_jacobi_value A 0 hs₂ (L u) f := by
    rw [has_jacobi_value_iff_lower_orders A 0 (by omega : 2 ≤ s+2),
      has_jacobi_value_iff_lower_orders A 0 hs₂]
    have he : lowerLinkSobolevCLM A hs₂ (L u) = lowerLinkSobolevCLM A (by omega : 2 ≤ s+2) u := by
      apply Subtype.ext
      simp only [L, lowerLinkSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM]
    rw [he]
  constructor
  · rintro ⟨u,hu,h⟩
    exact (agrees_at_lower_order_iff A _ _ _).mp hu ▸ (hJ u).mp h
  · intro h
    obtain ⟨K,hK⟩ := exists_weakJacobiEllipticLift A hs s hs₂
    have he := hK q f h
    exact ⟨K (q,f), (agrees_at_lower_order_iff A _ _ _).mpr he, (hJ _).mpr (he.symm ▸ h)⟩

private theorem closedPair_of_tendsto {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (P : X → Y → Prop) (hP : IsClosed {xy : X × Y | P xy.1 xy.2})
    {x : ℕ → X} {y : ℕ → Y} {a : X} {b : Y}
    (hx : Tendsto x atTop (𝓝 a)) (hy : Tendsto y atTop (𝓝 b)) (h : ∀ i, P (x i) (y i)) :
    P a b :=
  hP.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall h)

/-- Convergence in both lower-order Sobolev entries preserves the full graph. -/
theorem exists_jacobiLift_of_tendsto (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs₂ : 2 ≤ s) {q f : ℕ → LinkSobolev A s} {q' f' : LinkSobolev A s}
    (hq : Tendsto q atTop (𝓝 q')) (hf : Tendsto f atTop (𝓝 f'))
    (hJ : ∀ i, ∃ u : LinkSobolev A (s+2), agrees_at_lower_order A (Nat.le_add_right s 2) u (q i) ∧
      has_jacobi_value A 0 (by omega : 2 ≤ s+2) u (f i)) :
    ∃ u : LinkSobolev A (s+2), agrees_at_lower_order A (Nat.le_add_right s 2) u q' ∧
      has_jacobi_value A 0 (by omega : 2 ≤ s+2) u f' := by
  apply (exists_jacobiLift_iff A hs hs₂ q' f').mpr
  exact closedPair_of_tendsto (fun q f : LinkSobolev A s => has_jacobi_value A 0 hs₂ q f)
    (isClosed_jacobi_pair A 0 hs₂) hq hf (fun i => (exists_jacobiLift_iff A hs hs₂ (q i) (f i)).mp (hJ i))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Both radial operators are continuous functions of the first two weighted
base jets at a fixed positive radius. -/
theorem tendsto_modelOps_of_weightedJets (k : ℕ) {z : ℕ → Point n → E} {w : Point n → E}
    {p : Point n} (hr : p.1 ≠ 0)
    (hG : Tendsto (fun i => cylGradient (z i) p) atTop (𝓝 (cylGradient w p)))
    (hH : Tendsto (fun i => weightedHessian (z i) p) atTop (𝓝 (weightedHessian w p))) :
    Tendsto (fun i => translationOp k (z i) p) atTop (𝓝 (translationOp k w p)) ∧
    Tendsto (fun i => degreeOneOp k (z i) p) atTop (𝓝 (degreeOneOp k w p)) := by
  have hD : Tendsto (fun i => dirDeriv (radialDir n) (z i) p) atTop (𝓝 (dirDeriv (radialDir n) w p)) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n+1) => E) 0).continuous.tendsto _).comp hG
  have hDD (j : Fin (n+1)) :
      Tendsto (fun i => dirDeriv (coordDir n j) (dirDeriv (coordDir n j) (z i)) p) atTop
        (𝓝 (dirDeriv (coordDir n j) (dirDeriv (coordDir n j) w) p)) := by
    let P := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n+1) => E) j
    let Q := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n+1) => PiLp 2 (fun _ : Fin (n+1) => E)) j
    have hscaled : Tendsto (fun i => p.1 • dirDeriv (coordDir n j) (dirDeriv (coordDir n j) (z i)) p)
        atTop (𝓝 (p.1 • dirDeriv (coordDir n j) (dirDeriv (coordDir n j) w) p)) :=
      ((P.comp Q).continuous.tendsto _).comp hH
    simpa only [inv_smul_smul₀ hr] using hscaled.const_smul p.1⁻¹
  have hsum := tendsto_finsetSum Finset.univ (fun j (_ : j ∈ Finset.univ) => hDD (Fin.succ j))
  exact ⟨((hDD 0).add (hD.const_smul _)).add hsum, ((hDD 0).add (hD.const_smul _)).add hsum⟩

/-- A derivative of the source along axial lines determines the pointwise
limit of its signed quotients. -/
theorem HasAxialDerivativeOn.tendsto_diffQuot {v : Vec n} {R : ℝ} {u u' : Point n → E}
    (h : HasAxialDerivativeOn v R u u') {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    {p : Point n} (hp : p ∈ cylinder n R) :
    Tendsto (fun i => tangentialDiffQuot (t i) v u p) atTop (𝓝 (u' p)) := by
  have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp (h p hp)).comp ht
  simpa only [tangentialDiffQuot, zero_add, zero_smul, spineRescale, one_mul, one_smul,
    Prod.mk.eta, Function.comp_def] using hlim

end Schauder.Analyticity
