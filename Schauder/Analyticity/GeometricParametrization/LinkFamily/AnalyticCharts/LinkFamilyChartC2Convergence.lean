import Schauder.Analyticity.Foundations.StandingHypotheses.LinkModel

/-! # Joint smoothness gives compact-open C² convergence of the link height -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff Topology

variable {d l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem continuousOn_angular_slice_jet
    {U : Set E} {S : Set (Vec l)} (hU : IsOpen U) (hS : IsOpen S)
    {f : E × Vec l → Vec d} (hf : ContDiffOn ℝ ∞ f (U ×ˢ S)) (j : ℕ) :
    ContinuousOn (fun z : E × Vec l => iteratedFDeriv ℝ j (fun q => f (z.1, q)) z.2)
      (U ×ˢ S) := by
  let I := ContinuousLinearMap.inr ℝ E (Vec l)
  let L := ContinuousMultilinearMap.compContinuousLinearMapL
    (F := Vec d) (ι := Fin j) (fun _ => I)
  have hc : ContinuousOn (fun z => L (iteratedFDeriv ℝ j f z)) (U ×ˢ S) :=
    L.continuous.comp_continuousOn
      (ContinuousOn.continuousOn_iteratedFDeriv hf (hU.prod hS) (by simp))
  refine hc.congr ?_
  rintro ⟨b, p⟩ ⟨hb, hp⟩
  let a := (b, (0 : Vec l))
  let Q : Set (E × Vec l) := (fun z => a + z) ⁻¹' (U ×ˢ S)
  let g : E × Vec l → Vec d := fun z => f (a + z)
  have hQ : IsOpen Q := (hU.prod hS).preimage (continuous_const.add continuous_id)
  have hg : ContDiffOn ℝ ∞ g Q := hf.comp
    (contDiff_const.add contDiff_id).contDiffOn (fun _ hz => hz)
  have hpQ : I p ∈ Q := by simpa [Q, a, I] using ⟨hb, hp⟩
  have hQ' : IsOpen (I ⁻¹' Q) := hQ.preimage I.continuous
  have he := I.iteratedFDerivWithin_comp_right hg hQ.uniqueDiffOn hQ'.uniqueDiffOn hpQ
    (i := j) (by simp)
  rw [iteratedFDerivWithin_of_isOpen j hQ' (show p ∈ I ⁻¹' Q from hpQ),
    iteratedFDerivWithin_of_isOpen j hQ hpQ] at he
  have heq : g ∘ I = fun q => f (b, q) := by
    funext q
    simp [g, a, I]
  have hadd : a + I p = (b, p) := by simp [a, I]
  rw [heq, show iteratedFDeriv ℝ j g (I p) = iteratedFDeriv ℝ j f (a + I p) from
      iteratedFDeriv_comp_add_left j a (I p), hadd] at he
  exact he

/-- Heights that are jointly smooth in the parameter and chart variables and
vanish at zero converge to zero in the compact-open C² topology. -/
theorem tendsToZeroC2_of_joint_height
    (U : Set E) (v : E → NormalSection Γ) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv₀ : v 0 = 0)
    (w : U → SmoothNormalSection A) (hw : ∀ b : U, (w b).val = v b.val)
    (hJoint : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : E × Vec l => (v z.1 (A.param i z.2)).val)
        (U ×ˢ (A.param i).source)) :
    tendsToZeroC2 A w (𝓝 (⟨0, h₀⟩ : U)) := by
  intro i K hK hKS j _ η hη
  let f : E × Vec l → Vec d := fun z => (v z.1 (A.param i z.2)).val
  have hc := continuousOn_angular_slice_jet hU (A.param i).open_source (hJoint i) j
  have hbound : ∀ᶠ b : E in 𝓝 0, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (fun q => f (b, q)) p‖ < η := by
    apply hK.eventually_forall_of_forall_eventually
    intro p hp
    have hmem : (0, p) ∈ U ×ˢ (A.param i).source := ⟨h₀, hKS hp⟩
    have hC := (hc (0, p) hmem).continuousAt ((hU.prod (A.param i).open_source).mem_nhds hmem)
    have hzero : (fun q => f (0, q)) = 0 := by
      funext q
      simp [f, hv₀]
    refine hC.norm.eventually_lt continuousAt_const ?_
    change ‖iteratedFDeriv ℝ j (fun q => f (0, q)) p‖ < η
    simpa [hzero] using hη
  have hsub : Tendsto (Subtype.val : U → E) (𝓝 (⟨0, h₀⟩ : U)) (𝓝 0) :=
    continuous_subtype_val.continuousAt
  filter_upwards [hsub.eventually hbound] with b hb p hp
  simpa only [hw b] using hb p hp

end Schauder.Analyticity
