import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiLinearization
import Schauder.Geometry.Link.Jacobi.LinkJacobiLinear

/-! # The signed high-mode source of the projected minimal-submanifold system -/

namespace Schauder.Analyticity

open scoped ContDiff InnerProductSpace

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
  (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

/-- The order-zero geometric Hilbert space orthogonal to the translation and
degree-one modes. -/
abbrev simonHighL2Space (k : ℕ) : Submodule ℝ (LinkJetL2 A 0) :=
  linkSobolevSubspace A 0 ⊓ (simonModelLowSpace A k)ᗮ

/-- The high block of the model operator multiplied by the physical radius.
The stored link Jacobi section carries the negative Jacobi sign. -/
def simonScaledHighJacobi (k : ℕ) (h : Point n → SmoothNormalSection A) (p : Point n) :
    LinkJetL2 A 0 :=
  let H := fun q => (smoothLinkSobolev A hs 0 (h q)).val
  let J := (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (h p))).val
  p.1 • (translationOp k H p - (p.1 ^ 2)⁻¹ • J)

variable (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ)
  (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
  (h : Point n → SmoothNormalSection A) (p : Point n)

/-- At positive radius, testing the scaled physical high Euler expression
amounts to dividing the physical balance by its radial density factor. -/
def simonHighEulerTested (η : SmoothNormalSection A) : ℝ :=
  simonPhysicalTestedBalance A D v hk a b (simonJacobiFixedField A ∘ h)
    0 0 (simonJacobiFixedField A η) p / p.1 ^ (k - 2)

/-- The signed high source against a fixed smooth high test, defined on trial
fields before imposing stationarity. -/
def simonHighSourceTested (η : SmoothNormalSection A) : ℝ :=
  ⟪simonScaledHighJacobi A hs k h p, (smoothLinkSobolev A hs 0 η).val⟫_ℝ -
    simonHighEulerTested A D v hk a b h p η

/-- A geometric high vector represents the scaled physical Euler expression
when its pairing gives the physical balance against every smooth high test. -/
def IsSimonHighEulerRepresentative (z : LinkJetL2 A 0) : Prop :=
  z ∈ simonHighL2Space A k ∧ ∀ η : SmoothNormalSection A,
    is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
    ⟪z, (smoothLinkSobolev A hs 0 η).val⟫_ℝ = simonHighEulerTested A D v hk a b h p η

/-- Smooth high tests uniquely identify the geometric high Euler vector. -/
theorem IsSimonHighEulerRepresentative.unique {z w : LinkJetL2 A 0}
    (hz : IsSimonHighEulerRepresentative A hs D v hk a b h p z)
    (hw : IsSimonHighEulerRepresentative A hs D v hk a b h p w) : z = w :=
  eq_of_simonHighPairings (hs := hs) hz.1 hw.1 fun η hη => (hz.2 η hη).trans (hw.2 η hη).symm

/-- The signed geometric source, wherever the physical Euler expression has a
geometric high representative. The model operator enters with a plus sign. -/
def simonHighSource
    (he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk a b h p z) : LinkJetL2 A 0 :=
  simonScaledHighJacobi A hs k h p - he.choose

/-- Pairing the geometric source with a smooth high test gives the signed
off-shell balance. -/
theorem simonHighSource_pairing
    (he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk a b h p z)
    (η : SmoothNormalSection A) (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η)) :
    ⟪simonHighSource A hs D v hk a b h p he, (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
      simonHighSourceTested A hs D v hk a b h p η := by
  rw [simonHighSource, inner_sub_left, he.choose_spec.2 η hη]
  rfl

/-- On a represented field the explicit Euler vector gives the same source
as the geometric definition. -/
theorem simonHighSource_eq_sub
    (he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk a b h p z)
    {z : LinkJetL2 A 0} (hz : IsSimonHighEulerRepresentative A hs D v hk a b h p z) :
    simonHighSource A hs D v hk a b h p he = simonScaledHighJacobi A hs k h p - z :=
  congrArg (simonScaledHighJacobi A hs k h p - ·) (he.choose_spec.unique A hs D v hk a b h p hz)

open private translationOp_mem_closedSubspace from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiHighRange

/-- The signed source lies in the geometric high space for a smooth high
height over a minimal reference link. -/
theorem simonHighSource_mem
    (he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk a b h p z)
    (hmin : is_minimal_spherical_link A)
    (hreg : ContDiff ℝ 2 (fun q => (smoothLinkSobolev A hs 0 (h q)).val))
    (hhigh : ∀ q, is_high_link_section A k (smoothLinkSobolev A hs 0 (h q))) :
    simonHighSource A hs D v hk a b h p he ∈ simonHighL2Space A k := by
  let H := fun q => (smoothLinkSobolev A hs 0 (h q)).val
  let J := (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (h p))).val
  let S := (simonModelLowSpace A k)ᗮ
  let _ : CompleteSpace S := (simonModelLowSpace A k).isClosed_orthogonal.completeSpace_coe
  let _ : CompleteSpace (linkSobolevSubspace A 0) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).completeSpace_coe
  have hfix (q : Point n) : linkHighProjection A k (H q) = H q := by
    simpa only [is_high_link_section, lowerLinkJet_smoothLinkSobolev] using hhigh q
  have hH (q : Point n) : H q ∈ S := (simonModel_high_iff_orthogonal A _).mp (hfix q)
  have hJ : J ∈ S := (simonModel_high_iff_orthogonal A _).mp
    (simonNegativeLinkJacobi_high A hs hmin (h p) (hfix p))
  apply Submodule.sub_mem _ ((simonHighL2Space A k).smul_mem _ ?_) he.choose_spec.1
  exact ⟨(linkSobolevSubspace A 0).sub_mem
      (translationOp_mem_closedSubspace (linkSobolevSubspace A 0) H hreg
        (fun q => (smoothLinkSobolev A hs 0 (h q)).property) p)
      ((linkSobolevSubspace A 0).smul_mem _
        (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs (h p))).property),
    S.sub_mem (translationOp_mem_closedSubspace S H hreg hH p) (S.smul_mem _ hJ)⟩

/-- The continuous representative of the zero angular section is zero. -/
theorem simonJacobiFixedField_zeroSection :
    simonJacobiFixedField A (SimonCompactJacobiTest.zeroSection A) = 0 := by
  ext θ
  rfl

private theorem simonNegativeLinkJacobi_zeroSection_ambient (θ : Γ) :
    ((simonNegativeLinkJacobi A hs (SimonCompactJacobiTest.zeroSection A)).val θ).val = 0 := by
  obtain ⟨i, hi⟩ := A.covers θ
  let x : (A.param i).source := ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
  have hx : A.param i x.val = θ := (A.param i).right_inv hi
  rw [← hx, simonNegativeLinkJacobi_chart A hs (SimonCompactJacobiTest.zeroSection A) i x]
  let Z := SimonCompactJacobiTest.zeroSection A
  have hlin := A.linkJacobiAt_linear_combination hs Z Z Z 0 0
    (fun z => by simp [Z, SimonCompactJacobiTest.zeroSection]) i x
  simpa only [zero_smul, add_zero, neg_zero] using congrArg Neg.neg hlin

variable [CompactSpace Γ]

/-- The scaled high model operator annihilates the identically zero height. -/
theorem simonScaledHighJacobi_zeroSection (k : ℕ) (p : Point n) :
    simonScaledHighJacobi A hs k (fun _ => SimonCompactJacobiTest.zeroSection A) p = 0 := by
  let Z := SimonCompactJacobiTest.zeroSection A
  have hZ : (smoothLinkSobolev A hs 0 Z).val = 0 := by
    rw [← linkContinuousJetL_eq_smoothLinkSobolev A hs Z (0 : C(Γ, Vec d)) (fun _ => rfl), map_zero]
  have hJ : (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs Z)).val = 0 := by
    rw [← linkContinuousJetL_eq_smoothLinkSobolev A hs _ (0 : C(Γ, Vec d))
      (fun θ => (simonNegativeLinkJacobi_zeroSection_ambient A hs θ).symm), map_zero]
  change p.1 • (translationOp k (fun _ : Point n => (smoothLinkSobolev A hs 0 Z).val) p -
    (p.1 ^ 2)⁻¹ • (smoothLinkSobolev A hs 0 (simonNegativeLinkJacobi A hs Z)).val) = 0
  rw [hZ, hJ]
  have hder (e : Point n) : dirDeriv e (fun _ : Point n => (0 : LinkJetL2 A 0)) = fun _ => 0 := by
    funext q
    simp [dirDeriv]
  simp only [translationOp, hder, smul_zero, add_zero, Finset.sum_const_zero, sub_zero]

end
end Schauder.Analyticity
