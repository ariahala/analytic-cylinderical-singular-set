import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex
import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneModelEnergy

/-! # Orthogonal splitting of the full normal Jacobi index form on the product cone -/

namespace Schauder.Analyticity

open Set MeasureTheory Filter
open scoped InnerProductSpace ContDiff Topology
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)

private theorem high_dirDeriv {h : Point n → LinkJetL2 A 0} {p : Point n}
    (dh : DifferentiableAt ℝ h p) (hc : ∀ᶠ x in nhds p, linkHighProjection A k (h x) = h x)
    (v : Point n) : linkHighProjection A k (dirDeriv v h p) = dirDeriv v h p := by
  let S := simonModelLowSpace A k
  let _ : CompleteSpace S := (show IsClosed (S : Set (LinkJetL2 A 0)) from isClosed_closure).completeSpace_coe
  let L := S.orthogonalProjectionOnto
  have he : L ∘ h =ᶠ[nhds p] fun _ => 0 :=
    hc.mono fun x hx => Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ((simonModel_high_iff_orthogonal A _).mp hx)
  apply (simonModel_high_iff_orthogonal A _).mpr
  apply Submodule.orthogonalProjectionOnto_eq_zero_iff.mp
  have hd := congrArg (fun D : Point n →L[ℝ] _ => D v)
    ((L.hasFDerivAt.comp p dh.hasFDerivAt).fderiv.symm.trans he.fderiv_eq)
  change L ((fderiv ℝ h p) v) = 0
  exact hd.trans (congrArg (fun D : Point n →L[ℝ] S => D v) (hasFDerivAt_const (0:S) p).fderiv)

/-- The cylinder differential of the actual normal velocity. Its radial
degree-one component differentiates the explicit factor of the radius. -/
theorem dirDeriv_simonModelNormalVelocity (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (h : Point n → LinkJetL2 A 0) (p v : Point n)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hh : DifferentiableAt ℝ h p) :
    dirDeriv v (fun x => simonModelNormalVelocity A hs (a x) (b x) (h x) x.1) p =
      simonModelNormalVelocity A hs (dirDeriv v a p) (v.1 • b p + p.1 • dirDeriv v b p) (dirDeriv v h p) 1 := by
  let T := (linkTranslationJetLinear A hs).toContinuousLinearMap
  let B := (linkDegreeOneSubspace A k).subtypeL
  have ht := T.hasFDerivAt.comp p ha.hasFDerivAt
  have he := B.hasFDerivAt.comp p hb.hasFDerivAt
  have hr : HasFDerivAt (fun x : Point n => x.1) (ContinuousLinearMap.fst ℝ ℝ (Vec n)) p :=
    (ContinuousLinearMap.fst ℝ ℝ (Vec n)).hasFDerivAt
  have hd := congrArg (fun L : Point n →L[ℝ] LinkJetL2 A 0 => L v)
    (((ht.add (hr.smul he)).add hh.hasFDerivAt).fderiv)
  simp only [simonModelNormalVelocity,one_smul,Submodule.coe_add,Submodule.coe_smul_of_tower]
  change dirDeriv v _ p = T (dirDeriv v a p) + (v.1 • B (b p) + p.1 • B (dirDeriv v b p)) + dirDeriv v h p
  change (fderiv ℝ (⇑T ∘ a + (fun x : Point n => x.1) • (⇑B ∘ b) + h) p) v = _
  have hfst : (ContinuousLinearMap.fst ℝ ℝ (Vec n)) v = v.1 := rfl
  simpa only [hfst,dirDeriv,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,Function.comp_apply,add_comm (p.1 • _)] using hd

/-- Squared norm of each cylinder derivative of the full normal variation
in the angular Hilbert space. -/
theorem norm_sq_dirDeriv_simonModelNormalVelocity (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (h : Point n → LinkJetL2 A 0) (p v : Point n)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) (hh : DifferentiableAt ℝ h p)
    (hc : ∀ᶠ x in nhds p, linkHighProjection A k (h x) = h x) :
    ‖dirDeriv v (fun x => simonModelNormalVelocity A hs (a x) (b x) (h x) x.1) p‖^2 =
      ‖linkTranslationJetLinear A hs (dirDeriv v a p)‖^2 +
      ‖v.1 • b p + p.1 • dirDeriv v b p‖^2 + ‖dirDeriv v h p‖^2 := by
  rw [dirDeriv_simonModelNormalVelocity A hs a b h p v ha hb hh,← real_inner_self_eq_norm_sq]
  have hv := high_dirDeriv A hh hc v
  rw [inner_simonModelNormalVelocity A hs hmin hk _ _ _ _ hv hv]
  simp only [one_mul,real_inner_self_eq_norm_sq]

/-- Radius-weighted normal index density of the full cone velocity after
angular integration. The angular slot applies the geometric link Jacobi operator. -/
def simonConeNormalIndexDensity (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (h : Point n → SmoothNormalSection A) (p : Point n) : ℝ :=
  let u x := simonModelNormalSection A hs (a x) (b x) (h x) x.1
  p.1^(k-1) * ((∑ j, ‖dirDeriv (coordDir n j) (fun x => (smoothLinkSobolev A hs 0 (u x)).val) p‖^2) +
    (p.1^2)⁻¹ * ∫ θ, ⟪((simonNegativeLinkJacobi A hs (u p)).val θ).val,((u p).val θ).val⟫_ℝ ∂A.riemannianVolume)

/-- The translation and complementary normal terms on the right of the
manuscript's quadratic area formula. -/
def simonTranslationHighIndexDensity (k : ℕ) (a : Point n → Vec d) (h : Point n → SmoothNormalSection A)
    (p : Point n) : ℝ :=
  p.1^(k-1) * ((∑ j, ‖linkTranslationJetLinear A hs (dirDeriv (coordDir n j) a p)‖^2) +
    (∑ j, ‖dirDeriv (coordDir n j) (fun x => (smoothLinkSobolev A hs 0 (h x)).val) p‖^2) +
    (p.1^2)⁻¹ * ∫ θ, ⟪((simonNegativeLinkJacobi A hs (h p)).val θ).val,((h p).val θ).val⟫_ℝ ∂A.riemannianVolume)

private theorem simonConeNormalIndexDensity_sub (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (h : Point n → SmoothNormalSection A)
    (hh : ∀ x, is_high_link_section A k (smoothLinkSobolev A hs 0 (h x))) {p : Point n} (hp : 0 < p.1)
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hd : DifferentiableAt ℝ (fun x => (smoothLinkSobolev A hs 0 (h x)).val) p) :
    simonConeNormalIndexDensity A hs a b h p - simonTranslationHighIndexDensity A hs k a h p =
      p.1^(k-1) * (‖b p + p.1 • dirDeriv (radialDir n) b p‖^2 + ((k:ℝ)-1)*‖b p‖^2 +
        ∑ i : Fin n, ‖p.1 • dirDeriv (tangentDir i) b p‖^2) := by
  let H := fun x => (smoothLinkSobolev A hs 0 (h x)).val
  have hc : ∀ᶠ x in nhds p, linkHighProjection A k (H x) = H x := Filter.Eventually.of_forall fun x => by
    simpa only [H,is_high_link_section,lowerLinkJet_smoothLinkSobolev] using hh x
  have hj := simonModelNormalSection_angular_pairing A hs hmin hk (a p) (a p) (b p) (b p) (h p) (h p)
    (hh p) (hh p) p.1 p.1
  dsimp only at hj
  have hcol (j : Fin (n+1)) := norm_sq_dirDeriv_simonModelNormalVelocity A hs hmin hk a b
    (fun x => (smoothLinkSobolev A hs 0 (h x)).val) p (coordDir n j) ha hb hd hc
  simp only [simonConeNormalIndexDensity,simonTranslationHighIndexDensity,simonModelNormalSection_jet,hcol,Finset.sum_add_distrib]
  rw [hj,real_inner_self_eq_norm_sq]
  have hsum : (∑ j, ‖(coordDir n j).1 • b p + p.1 • dirDeriv (coordDir n j) b p‖^2) =
      ‖b p + p.1 • dirDeriv (radialDir n) b p‖^2 +
        ∑ i : Fin n, ‖p.1 • dirDeriv (tangentDir i) b p‖^2 := by
    rw [Fin.sum_univ_succ]
    simp [coordDir,radialDir,tangentDir]
  rw [hsum]
  field_simp [hp.ne']
  ring

/-- The angularly integrated Jacobi index form of the full normal velocity
splits into its translation, high and degree-one energies. The latter has
radial weight r^(k+1) after the compact-support integration by parts. -/
theorem integral_simonConeNormalIndexDensity_sub (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (h : Point n → SmoothNormalSection A)
    (hh : ∀ x, is_high_link_section A k (smoothLinkSobolev A hs 0 (h x)))
    (ha : Differentiable ℝ a) (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b)
    (hsupp : ∀ p ∈ tsupport b, 0 < p.1)
    (hd : Differentiable ℝ (fun x => (smoothLinkSobolev A hs 0 (h x)).val)) (Ω : Set (Vec n)) :
    (∫ p in Ioi (0:ℝ) ×ˢ Ω, simonConeNormalIndexDensity A hs a b h p - simonTranslationHighIndexDensity A hs k a h p) =
      ∫ p in Ioi (0:ℝ) ×ˢ Ω, p.1^(k+1)*(∑ j, ‖dirDeriv (coordDir n j) b p‖^2) := by
  refine Eq.trans ?_ (degreeOne_model_energy (by omega : 1 ≤ k) b hb hc hsupp Ω)
  apply integral_congr_ae
  have hpos : ∀ᵐ p ∂(volume : Measure (Point n)).restrict (Ioi 0 ×ˢ Ω), 0 < p.1 := by
    apply Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (Set.prod_mono_right (s := Ioi (0:ℝ)) (Set.subset_univ Ω))))
    filter_upwards [ae_restrict_mem (μ := (volume : Measure (Point n))) (measurableSet_Ioi.prod MeasurableSet.univ)] with p hp
    exact hp.1
  filter_upwards [hpos] with p hp
  exact simonConeNormalIndexDensity_sub A hs hmin hk a b h hh hp (ha p) (hb.differentiable one_ne_zero p) (hd p)

end
end Schauder.Analyticity
