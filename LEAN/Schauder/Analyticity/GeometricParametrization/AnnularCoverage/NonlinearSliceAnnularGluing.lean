import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularPhysicalSobolevJets

/-! # Gluing physical slices from solved annuli -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal Topology
open private spineUnscale spineUnscale_spineRescale spineRescale_spineUnscale
  contDiff_spineUnscale from Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTest

variable {n d : ℕ} {E B : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The physical image of the base ball of radius `1/8` at unit radius. -/
noncomputable def physicalAnnularBaseBall (c : Point n) : Set (Point n) :=
  ball c (c.1 / 8)

theorem image_spineRescale_unitBaseBall {c : Point n} (hc : 0 < c.1) :
    spineRescale c.2 c.1 '' ball ((1, 0) : Point n) (1 / 8) =
      physicalAnnularBaseBall c := by
  simpa only [physicalAnnularBaseBall, spineRescale, mul_one, smul_zero, add_zero,
    mul_one_div, Prod.eta] using image_spineRescale_ball c.2 hc ((1, 0) : Point n) (1 / 8)

theorem isOpen_iUnion_physicalAnnularBaseBall {ι : Type*} (c : ι → Point n) :
    IsOpen (⋃ i, physicalAnnularBaseBall (c i)) :=
  isOpen_iUnion fun _ => isOpen_ball

theorem radial_pos_of_mem_physicalAnnularBaseBall {c p : Point n} (hc : 0 < c.1)
    (hp : p ∈ physicalAnnularBaseBall c) : 0 < p.1 := by
  have hball : max (dist p.1 c.1) (dist p.2 c.2) < c.1 / 8 := by
    simpa only [← Prod.dist_eq] using (mem_ball.mp hp)
  have hdist : dist p.1 c.1 < c.1 / 8 :=
    (le_max_left _ (dist p.2 c.2)).trans_lt hball
  rw [Real.dist_eq] at hdist
  have hleft := (abs_sub_lt_iff.mp hdist).2
  linarith only [hleft, hc]

/-- Taking every center with `0 < ρ < τ/16` and `‖y‖ < τ` covers the
punctured base cylinder used to choose the local Simon slices. -/
theorem simonBase_subset_iUnion_physicalAnnularBaseBall (τ : ℝ) :
    Ioo (0 : ℝ) (τ / 16) ×ˢ ball (0 : Vec n) τ ⊆
      ⋃ c : Ioo (0 : ℝ) (τ / 16) ×ˢ ball (0 : Vec n) τ,
        physicalAnnularBaseBall (c : Point n) := by
  intro p hp
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, mem_ball_self (div_pos hp.1.1 (by norm_num))⟩

/-- Normalize the radial and axial coordinates about a physical annulus center. -/
noncomputable def physicalAnnularCoordinates (c p : Point n) : Point n :=
  spineUnscale c.2 c.1 p

theorem physicalAnnularCoordinates_spineRescale {c : Point n} (hc : c.1 ≠ 0) (e : Point n) :
    physicalAnnularCoordinates c (spineRescale c.2 c.1 e) = e :=
  spineUnscale_spineRescale c.2 hc e

theorem spineRescale_physicalAnnularCoordinates {c : Point n} (hc : c.1 ≠ 0) (p : Point n) :
    spineRescale c.2 c.1 (physicalAnnularCoordinates c p) = p :=
  spineRescale_spineUnscale c.2 hc p

theorem physicalAnnularCoordinates_eq (c p : Point n) :
    physicalAnnularCoordinates c p = (c.1⁻¹ * p.1, c.1⁻¹ • (p.2 - c.2)) :=
  rfl

/-- A solved residual height is multiplied by the radius of its annulus
when expressed in physical coordinates. -/
noncomputable def physicalAnnularHeight (c : Point n) (v : Point n → E) :
    Point n → E :=
  fun p => c.1 • v (physicalAnnularCoordinates c p)

/-- Dividing the decoded height by the physical radius gives the same function
as decoding the normalized divided height. -/
theorem physicalAnnularHeight_div_radius {l : ℕ} {Γ : Set (Vec l)} [CompactSpace Γ]
    {c : Point n} (v : Point n → C(Γ, Vec l)) (p : Point n) :
    p.1⁻¹ • physicalAnnularHeight c v p = annularPhysicalHeightQuotient c.2 c.1 v p := by
  change p.1⁻¹ • (c.1 • v (physicalAnnularCoordinates c p)) =
    (c.1⁻¹ * p.1)⁻¹ • v (physicalAnnularCoordinates c p)
  rw [smul_smul, mul_inv_rev, inv_inv]

/-- The local center is dilated and then translated by the center of the
rescaling. The link label has neither an amplitude nor a translation. -/
noncomputable def physicalAnnularGauge (c : Point n) (a₀ : Vec d)
    (g : Point n → Vec d × B) : Point n → Vec d × B :=
  fun p => (a₀ + c.1 • (g (physicalAnnularCoordinates c p)).1, (g (physicalAnnularCoordinates c p)).2)

theorem physicalAnnularHeight_spineRescale {c : Point n} (hc : c.1 ≠ 0)
    (v : Point n → E) (e : Point n) :
    physicalAnnularHeight c v (spineRescale c.2 c.1 e) = c.1 • v e := by
  simp only [physicalAnnularHeight, physicalAnnularCoordinates_spineRescale hc]

theorem physicalAnnularGauge_spineRescale {c : Point n} (hc : c.1 ≠ 0) (a₀ : Vec d)
    (g : Point n → Vec d × B) (e : Point n) :
    physicalAnnularGauge c a₀ g (spineRescale c.2 c.1 e) = (a₀ + c.1 • (g e).1, (g e).2) := by
  simp only [physicalAnnularGauge, physicalAnnularCoordinates_spineRescale hc]

private theorem exists_contDiffOn_iUnion_of_eqOn_inter {ι : Type*}
    {S : ι → Set (Point n)} {f : ι → Point n → E}
    (hS : ∀ i, IsOpen (S i)) (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (S i))
    (heq : ∀ i j, EqOn (f i) (f j) (S i ∩ S j)) :
    ∃ u : Point n → E, ContDiffOn ℝ ∞ u (⋃ i, S i) ∧ ∀ i, EqOn u (f i) (S i) := by
  classical
  let lift := iUnionLift S (fun i x => f i x)
    (fun i j x hi hj => heq i j ⟨hi, hj⟩) (⋃ i, S i) Subset.rfl
  let u (x : Point n) := if h : x ∈ ⋃ i, S i then lift ⟨x, h⟩ else 0
  have hu (i : ι) : EqOn u (f i) (S i) := by
    intro x hx
    unfold u
    rw [dite_eq_left (mem_iUnion.mpr ⟨i, hx⟩)]
    exact iUnionLift_of_mem _ hx
  exact ⟨u, ContDiffOn.iUnion_of_isOpen (fun i => (hf i).congr (hu i)) hS, hu⟩

variable [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Agreement of the decoded solved height and gauge on the physical
overlaps gives one smooth height and gauge on the open union. The same fields
recover the normalized solved data throughout each unit base ball. -/
theorem exists_gluedPhysicalAnnularSlice {ι : Type*} (c : ι → Point n)
    (hc : ∀ i, 0 < (c i).1) (a₀ : ι → Vec d)
    (v : ι → Point n → E) (g : ι → Point n → Vec d × B)
    (hv : ∀ i, ContDiffOn ℝ ∞ (v i) (unitAnnulusNormalizedBase n))
    (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (unitAnnulusNormalizedBase n))
    (hV : ∀ i j, EqOn (physicalAnnularHeight (c i) (v i)) (physicalAnnularHeight (c j) (v j))
      (physicalAnnularBaseBall (c i) ∩ physicalAnnularBaseBall (c j)))
    (hG : ∀ i j, EqOn (physicalAnnularGauge (c i) (a₀ i) (g i))
      (physicalAnnularGauge (c j) (a₀ j) (g j))
      (physicalAnnularBaseBall (c i) ∩ physicalAnnularBaseBall (c j))) :
    ∃ (V : Point n → E) (G : Point n → Vec d × B),
      ContDiffOn ℝ ∞ V (⋃ i, physicalAnnularBaseBall (c i)) ∧
      ContDiffOn ℝ ∞ G (⋃ i, physicalAnnularBaseBall (c i)) ∧
      ∀ i, EqOn V (physicalAnnularHeight (c i) (v i)) (physicalAnnularBaseBall (c i)) ∧
        EqOn G (physicalAnnularGauge (c i) (a₀ i) (g i)) (physicalAnnularBaseBall (c i)) ∧
        ∀ e ∈ ball ((1, 0) : Point n) (1 / 8),
          annularRescaledHeight (c i).2 (c i).1 V e = v i e ∧
          (spineRescale (c i).2 (c i).1 e).1⁻¹ • V (spineRescale (c i).2 (c i).1 e) =
            e.1⁻¹ • v i e ∧
          annularRescaledCenter (c i).2 (c i).1 (a₀ i) (Prod.fst ∘ G) e = (g i e).1 ∧
          annularRescaledLabel (c i).2 (c i).1 (Prod.snd ∘ G) e = (g i e).2 := by
  have hMap (i : ι) :
      MapsTo (spineUnscale (c i).2 (c i).1) (physicalAnnularBaseBall (c i))
        (unitAnnulusNormalizedBase n) := by
    intro p hp
    rw [← image_spineRescale_unitBaseBall (hc i)] at hp
    obtain ⟨e, he, rfl⟩ := hp
    rw [spineUnscale_spineRescale _ (hc i).ne']
    exact closedBall_subset_unitAnnulusNormalizedBase n (ball_subset_closedBall he)
  have hv' (i : ι) : ContDiffOn ℝ ∞ (physicalAnnularHeight (c i) (v i))
      (physicalAnnularBaseBall (c i)) :=
    ((hv i).comp (contDiff_spineUnscale _ _).contDiffOn (hMap i)).const_smul _
  have hg' (i : ι) : ContDiffOn ℝ ∞ (physicalAnnularGauge (c i) (a₀ i) (g i))
      (physicalAnnularBaseBall (c i)) := by
    have h := (hg i).comp (contDiff_spineUnscale _ _).contDiffOn (hMap i)
    exact (contDiffOn_const.add (h.fst.const_smul _)).prodMk h.snd
  obtain ⟨V, hVs, hVe⟩ := exists_contDiffOn_iUnion_of_eqOn_inter (fun _ => isOpen_ball) hv' hV
  obtain ⟨G, hGs, hGe⟩ := exists_contDiffOn_iUnion_of_eqOn_inter (fun _ => isOpen_ball) hg' hG
  refine ⟨V, G, hVs, hGs, fun i => ⟨hVe i, hGe i, ?_⟩⟩
  intro e he
  have hp : spineRescale (c i).2 (c i).1 e ∈ physicalAnnularBaseBall (c i) := by
    rw [← image_spineRescale_unitBaseBall (hc i)]
    exact mem_image_of_mem _ he
  have hve := (hVe i hp).trans (physicalAnnularHeight_spineRescale (hc i).ne' (v i) e)
  have hge := (hGe i hp).trans (physicalAnnularGauge_spineRescale (hc i).ne' (a₀ i) (g i) e)
  have hcancel (z : E) : (c i).1⁻¹ • ((c i).1 • z) = z := by
    rw [smul_smul, inv_mul_cancel₀ (hc i).ne', one_smul]
  have hres : annularRescaledHeight (c i).2 (c i).1 V e = v i e := by
    unfold annularRescaledHeight
    rw [hve, hcancel]
  refine ⟨hres, ?_, ?_, ?_⟩
  · exact (congrFun (annularRescaledHeight_div_radius (c i).2 (c i).1 V) e).symm.trans
      (congrArg (e.1⁻¹ • ·) hres)
  · simp only [annularRescaledCenter, Function.comp_apply, hge, add_sub_cancel_left,
      smul_smul, inv_mul_cancel₀ (hc i).ne', one_smul]
  · simp only [annularRescaledLabel, Function.comp_apply, hge]

end Schauder.Analyticity
