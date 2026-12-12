import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSystemDerivativeLimit
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrialDerivative
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationRemainderSystem
import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.StationaryLowModeWeakFromClassical

/-! # Axial derivatives preserve the full stationary linear system -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

set_option maxHeartbeats 2400000
set_option maxRecDepth 2000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R S : ℝ}

/-- The full fixed-domain system passes to a derivative trial along a sequence
with pointwise limits of the weighted gradients and Hessians. -/
theorem MinimalLinearSystemOn.axialDerivativeTrial_of_limits
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s) (hk : 2 ≤ k) (hR : 0 < R)
    (T : SimonWeakTranslationTrial A k n s S)
    {fH gH : Point n → LinkSobolev A s} {f₀ g₀ : Point n → Vec d}
    {f₁ g₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    (h : MinimalLinearSystemOn A k S T.height fH T.center f₀ T.label f₁)
    (j : Fin n) (t : ℕ → ℝ) (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (α : ℝ≥0) (hT : T.mixedSeminorm α < ⊤) (D : SimonWeakTranslationTrial A k n s R) :
    let v : Vec n := EuclideanSpace.single j 1
    (∀ i, ‖t i • v‖ + R ≤ S) →
    D.height = dirDeriv (0,v) T.height → D.center = dirDeriv (0,v) T.center →
    D.label = dirDeriv (0,v) T.label → D.mixedSeminorm α < ⊤ →
    SimonWeakTranslationTrial.AxialTwoJetLimit v t R T.height →
    SimonWeakTranslationTrial.AxialTwoJetLimit v t R T.center →
    SimonWeakTranslationTrial.AxialTwoJetLimit v t R T.label →
    HasAxialDerivativeOn v R fH gH → HasAxialDerivativeOn v R f₀ g₀ →
    HasAxialDerivativeOn v R f₁ g₁ → cylMinimalYOn A k α 1 (cylinder n R) gH g₀ g₁ < ⊤ →
    MinimalLinearSystemOn A k R D.height gH D.center g₀ D.label g₁ := by
  intro v hfit hDH hD₀ hD₁ hFin hH hlow h₁ hgH hg₀ hg₁ hY
  have hRS := (le_add_of_nonneg_left (norm_nonneg _)).trans (hfit 0)
  have sub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (ball_subset_ball hRS)
  have terms (T' : SimonWeakTranslationTrial A k n s R) := cylMinimalXOn_summands_le A k α R
    (show cylMinimalXOn A k α 1 (cylinder n R) T'.height T'.center T'.label T'.angularGradient
      T'.mixedHessian T'.angularHessian ≤ T'.mixedSeminorm α from le_rfl)
  have htD := terms D
  have hterms := cylMinimalXOn_summands_le A k α S
    (show cylMinimalXOn A k α 1 (cylinder n S) T.height T.center T.label T.angularGradient
      T.mixedHessian T.angularHessian ≤ T.mixedSeminorm α from le_rfl)
  have hGrad := cylSup_lt_top_of_cylHolder_lt_top (hterms.2.2.2.1.trans_lt hT)
  have hAnc : cylSup R D.center < ⊤ := by
    apply lt_of_le_of_lt _ hGrad
    refine iSup_le fun p => ?_
    apply (ENNReal.ofReal_le_ofReal ?_).trans (le_iSup (fun x : cylinder n S =>
      ENNReal.ofReal ‖cylGradient T.center x.val‖) ⟨p.val, sub p.property⟩)
    rw [hD₀]
    exact PiLp.norm_apply_le (cylGradient T.center p.val) j.succ
  have hfin₁ := cylSup_lt_top_of_cylHolder_lt_top (htD.2.2.2.2.2.1.trans_lt hFin)
  have hY' : cylHolder α R gH + cylHolder α R g₀ + cylHolder α R g₁ < ⊤ := by
    simpa only [cylMinimalYOn,cylScaledHolderOn_one_cylinder] using hY
  have hSup₀ := cylSup_lt_top_of_cylHolder_lt_top (ENNReal.add_lt_top.mp (ENNReal.add_lt_top.mp hY').1).2
  have hSup₁ := cylSup_lt_top_of_cylHolder_lt_top (ENNReal.add_lt_top.mp hY').2
  have hEq₀ (p : Point n) (hp : p ∈ cylinder n R) : translationOp k D.center p = p.1⁻¹ • g₀ p := by
    rw [hD₀]
    have hop := (tendsto_modelOps_of_weightedJets k hp.1.1.ne' (hlow.2.1 p hp) (hlow.2.2 p hp)).1
    exact tendsto_nhds_unique (hop.congr fun i =>
      translationOp_tangentialDiffQuot_eq_source k (t i) v (hfit i) T.contDiffOn_center h.translationEquation p hp)
      ((hg₀.tendsto_diffQuot ht hp).const_smul p.1⁻¹)
  have hEq₁ (p : Point n) (hp : p ∈ cylinder n R) : degreeOneOp k D.label p = (p.1^2)⁻¹ • g₁ p := by
    rw [hD₁]
    have hop := (tendsto_modelOps_of_weightedJets k hp.1.1.ne' (h₁.2.1 p hp) (h₁.2.2 p hp)).2
    exact tendsto_nhds_unique (hop.congr fun i =>
      degreeOneOp_tangentialDiffQuot_eq_source k (t i) v (hfit i) T.contDiffOn_label h.degreeOneEquation p hp)
      ((hg₁.tendsto_diffQuot ht hp).const_smul (p.1^2)⁻¹)
  refine ⟨fun p hp => ⟨D.high p hp, is_high_link_section_of_tendsto A k (hgH.tendsto_diffQuot ht hp)
    (Eventually.of_forall fun i => is_high_link_section_tangentialDiffQuot A k v (hfit i)
      (fun x hx => (h.high x hx).2) p hp)⟩, D.contDiffOn_divided,
    cylSup_lt_top_of_cylHolder_lt_top (htD.1.trans_lt hFin), D.contDiffOn_center, hAnc,
    D.contDiffOn_label, hfin₁, ?_, hEq₀, hEq₁,
    translation_weak_on_of_classical hR hk D.contDiffOn_center (fun _ => norm_le_toReal_cylSup hAnc)
      (fun _ => norm_le_toReal_cylSup (cylSup_lt_top_of_cylHolder_lt_top (htD.2.2.2.1.trans_lt hFin)))
      (fun _ => norm_le_toReal_cylSup hSup₀) hEq₀,
    degree_one_weak_on_of_classical hR (by omega) D.contDiffOn_label (fun _ => norm_le_toReal_cylSup hfin₁)
      (fun _ => norm_le_toReal_cylSup (cylSup_lt_top_of_cylHolder_lt_top (htD.2.2.2.2.2.2.1.trans_lt hFin)))
      (fun _ => norm_le_toReal_cylSup hSup₁) hEq₁⟩
  intro p hp
  rw [hDH]
  have hval := tendsto_tangentialDiffQuot_sequence_at v ht
    ((T.contDiffOn_height.contDiffAt ((cylinderOpens n S).isOpen.mem_nhds (sub hp))).differentiableAt (by decide))
  have hop := (tendsto_modelOps_of_weightedJets k hp.1.1.ne' (hH.2.1 p hp) (hH.2.2 p hp)).1
  exact exists_jacobiLift_of_tendsto A hs hs₂ (hval.const_smul p.1⁻¹)
    ((hop.const_smul p.1).sub (hgH.tendsto_diffQuot ht hp))
    (fun i => high_jacobi_equation_tangentialDiffQuot A k v (hfit i) T.height fH h.highSmooth h.highEquation p hp)

end Schauder.Analyticity
