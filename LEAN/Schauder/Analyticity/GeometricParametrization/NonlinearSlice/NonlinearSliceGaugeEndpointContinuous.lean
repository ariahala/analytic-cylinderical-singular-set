import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeEndpointFields
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularLift

/-! # Continuous angular realizations of the physical gauge endpoint fields -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff Topology

noncomputable section

variable (B : Type*) [NormedAddCommGroup B] [NormedSpace ℝ B] (d n : ℕ)

/-- The gauge zero solve places the base variables before the trial variables.
Reordering the product preserves its norm. -/
def unitAnnulusGaugeBaseTrialIso :
    Point n × (Vec d × B) ≃ₗᵢ[ℝ] UnitAnnulusGaugeParameters B d n :=
  (LinearIsometryEquiv.prodComm ℝ (Point n) (Vec d × B)).trans
    (LinearIsometryEquiv.prodAssoc ℝ (Vec d) B (Point n))

@[simp]
theorem unitAnnulusGaugeBaseTrialIso_apply (p : Point n × (Vec d × B)) :
    unitAnnulusGaugeBaseTrialIso B d n p = (p.2.1, p.2.2, p.1.1, p.1.2) :=
  rfl

/-- In the reordered coordinates the atlas interior is the base cylinder
times the trial ball. -/
theorem unitAnnulusGaugeBaseTrialIso_preimage_interior (δ : ℝ) :
    unitAnnulusGaugeBaseTrialIso B d n ⁻¹' unitAnnulusGaugeInterior δ =
      (Ioo (1 / 2 : ℝ) 2 ×ˢ ball (0 : Vec n) 1) ×ˢ ball (0 : Vec d × B) δ := by
  ext p
  change p.2.1 ∈ ball 0 δ ∧ p.2.2 ∈ ball 0 δ ∧
      (p.1.1 ∈ Ioo (1 / 2 : ℝ) 2 ∧ p.1.2 ∈ ball 0 1) ↔
    (p.1.1 ∈ Ioo (1 / 2 : ℝ) 2 ∧ p.1.2 ∈ ball 0 1) ∧ p.2 ∈ ball 0 δ
  simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
  tauto

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Both the jet norms and the two-point Hölder seminorm are preserved by an
isometric reordering of the base coordinates. -/
theorem HorizontalHolderBound.comp_linearIsometryEquiv {S : Set X} {f : X → Y}
    {m : ℕ} {γ C : ℝ} (h : HorizontalHolderBound S f m γ C) (I : E ≃ₗᵢ[ℝ] X) :
    HorizontalHolderBound (I ⁻¹' S) (f ∘ I) m γ C := by
  refine ⟨fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · rw [I.norm_iteratedFDeriv_comp_right f x j]
    exact h.1 j hj (I x) hx
  have hJ (p : E) :
      iteratedFDeriv ℝ m (f ∘ I) p =
        (iteratedFDeriv ℝ m f (I p)).compContinuousLinearMap
          fun _ => I.toContinuousLinearEquiv.toContinuousLinearMap := by
    simpa only [preimage_univ, iteratedFDerivWithin_univ,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv] using
      I.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right (s := (univ : Set X))
        f uniqueDiffOn_univ (x := p) (mem_univ (I p)) m
  rw [hJ x, hJ y]
  have hsub :
      (iteratedFDeriv ℝ m f (I x)).compContinuousLinearMap
          (fun _ => I.toContinuousLinearEquiv.toContinuousLinearMap) -
        (iteratedFDeriv ℝ m f (I y)).compContinuousLinearMap
          (fun _ => I.toContinuousLinearEquiv.toContinuousLinearMap) =
      (iteratedFDeriv ℝ m f (I x) - iteratedFDeriv ℝ m f (I y)).compContinuousLinearMap
          (fun _ => I.toContinuousLinearEquiv.toContinuousLinearMap) := by
    ext1 v
    rfl
  rw [hsub]
  have hn := ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv
    (iteratedFDeriv ℝ m f (I x) - iteratedFDeriv ℝ m f (I y)) (fun _ => I)
  rw [hn, ← I.isometry.dist_eq x y]
  exact h.2 (I x) hx (I y) hy

variable {B d n}
variable {l : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
variable {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
variable {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
variable {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}

set_option maxHeartbeats 1000000 in
/-- The same two continuous-space fields realize the physical endpoint normals,
their signed comparison jets, and any available ordinary endpoint bounds. The
isometric parameter change can be the identity or can put the radius and spine
variables first for the gauge zero comparison. -/
theorem UnitAnnulusGaugeEndpointFields.exists_continuousNormals
    (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a)
    (I : E ≃ₗᵢ[ℝ] UnitAnnulusGaugeParameters B d n) (ha : 0 ≤ a) :
    let S := I ⁻¹' unitAnnulusGaugeInterior (B := B) (d := d) (n := n) D.threshold
    ∃ f₀ f₁ : E → C(Γ, Vec d),
      ContDiffOn ℝ ∞ f₀ S ∧ ContDiffOn ℝ ∞ f₁ S ∧
      (∀ x ∈ S, ∀ θ, f₀ x θ = unitAnnulusRootNormalAt F.root 0 (I x) θ ∧
        f₁ x θ = unitAnnulusRootNormalAt F.root 1 (I x) θ) ∧
      (∀ j x, x ∈ S → ‖iteratedFDeriv ℝ j (f₁ - f₀) x‖ ≤ D.bound j * a) ∧
      ∀ j x, x ∈ S → ∀ {M₀ M₁ : ℝ}, 0 ≤ M₀ → 0 ≤ M₁ →
        (∀ θ : Γ,
          ‖iteratedFDeriv ℝ j (fun y => unitAnnulusRootNormalAt F.root 0 y θ) (I x)‖ ≤ M₀ ∧
          ‖iteratedFDeriv ℝ j (fun y => unitAnnulusRootNormalAt F.root 1 y θ) (I x)‖ ≤ M₁) →
        ‖iteratedFDeriv ℝ j f₀ x‖ ≤ M₀ ∧ ‖iteratedFDeriv ℝ j f₁ x‖ ≤ M₁ := by
  intro S
  let P := UnitAnnulusGaugeParameters B d n
  let V : Set P := unitAnnulusGaugeInterior D.threshold
  let : ContinuousSMul ℝ (Point n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (B × Point n) := Prod.continuousSMul
  let : ContinuousSMul ℝ P := Prod.continuousSMul
  let g (t : ℝ) := unitAnnulusRootNormalAt F.root t
  have hV : IsOpen V := isOpen_unitAnnulusGaugeInterior (B := B) (d := d) (n := n) D.threshold
  have ht₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have ht₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  obtain ⟨f₀, hf₀, hv₀, hj₀⟩ := exists_contDiffOn_continuousMap_of_pointwise_jets hV (g 0)
    (F.smooth 0 ht₀) (F.continuousJets 0 ht₀)
  obtain ⟨f₁, hf₁, hv₁, hj₁⟩ := exists_contDiffOn_continuousMap_of_pointwise_jets hV (g 1)
    (F.smooth 1 ht₁) (F.continuousJets 1 ht₁)
  have hmap : MapsTo I S V := fun _ hx => hx
  have hf₀I : ContDiffOn ℝ ∞ (f₀ ∘ I) S :=
    hf₀.comp_continuousLinearMap I.toContinuousLinearEquiv.toContinuousLinearMap
  have hf₁I : ContDiffOn ℝ ∞ (f₁ ∘ I) S :=
    hf₁.comp_continuousLinearMap I.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨f₀ ∘ I, f₁ ∘ I, hf₀I, hf₁I,
    fun x hx θ => ⟨hv₀ (I x) hx θ, hv₁ (I x) hx θ⟩, ?_, ?_⟩
  · intro j x hx
    let p := I x
    have hp : p ∈ V := hmap hx
    have hf₀j : ContDiffAt ℝ j f₀ p := (hf₀.contDiffAt (hV.mem_nhds hp)).of_le (by simp)
    have hf₁j : ContDiffAt ℝ j f₁ p := (hf₁.contDiffAt (hV.mem_nhds hp)).of_le (by simp)
    have heval (v : Fin j → P) (θ : Γ) :
        iteratedFDeriv ℝ j (f₁ - f₀) p v θ =
          iteratedFDeriv ℝ j (fun y => g 1 y θ - g 0 y θ) p v := by
      have h₀j : ContDiffAt ℝ j (fun y => g 0 y θ) p :=
        (F.smooth 0 ht₀ p hp θ).of_le (by simp)
      have h₁j : ContDiffAt ℝ j (fun y => g 1 y θ) p :=
        (F.smooth 1 ht₁ p hp θ).of_le (by simp)
      rw [iteratedFDeriv_sub_apply hf₁j hf₀j, fun_iteratedFDeriv_sub_apply h₁j h₀j]
      change iteratedFDeriv ℝ j f₁ p v θ - iteratedFDeriv ℝ j f₀ p v θ =
        iteratedFDeriv ℝ j (fun y => g 1 y θ) p v - iteratedFDeriv ℝ j (fun y => g 0 y θ) p v
      rw [hj₁ j p hp v θ, hj₀ j p hp v θ]
    change ‖iteratedFDeriv ℝ j ((f₁ - f₀) ∘ I) x‖ ≤ _
    rw [I.norm_iteratedFDeriv_comp_right]
    exact norm_iteratedFDeriv_continuousMap_le (mul_nonneg (D.bound_nonneg j) ha) heval
      (F.jet_sub_le j p hp)
  · intro j x hx M₀ M₁ hM₀ hM₁ hJ
    rw [I.norm_iteratedFDeriv_comp_right, I.norm_iteratedFDeriv_comp_right]
    exact ⟨norm_iteratedFDeriv_continuousMap_le hM₀ (hj₀ j (I x) (hmap hx)) (fun θ => (hJ θ).1),
      norm_iteratedFDeriv_continuousMap_le hM₁ (hj₁ j (I x) (hmap hx)) (fun θ => (hJ θ).2)⟩

end

end Schauder.Analyticity
