import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessAnnularOverlap

/-! # Regularity of the geometric points reconstructed from a solved Simon annulus -/

namespace Schauder.Analyticity

open Set Metric

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

noncomputable section

/-- The parametrization of the surface by a translation, a deformed link, and
a normal height transported to that link, in split transverse and axial coordinates. -/
def simonSlicePoint {B : Type*} (v : B → NormalSection Γ) (V : Point n → C(Γ,Vec d))
    (G : Point n → Vec d × B) (p : Point n) (θ : Γ) : Vec d × Vec n :=
  ((G p).1 + p.1 • linkDirection (v (G p).2) θ + linkPolarNormalTransportAt (v (G p).2) θ (V p θ),p.2)

theorem simonSlicePoint_spineRescale [CompactSpace Γ] {B : Type*} (v : B → NormalSection Γ)
    (N : Point n → C(Γ,Vec d)) (g : Point n → Vec d × B)
    (a : Vec d) {c : Point n} (hc : c.1 ≠ 0) (e : Point n) (θ : Γ) :
    simonSlicePoint v (physicalAnnularHeight c N) (physicalAnnularGauge c a g)
      (spineRescale c.2 c.1 e) θ = (a,c.2) + c.1 • simonSlicePoint v N g e θ := by
  simp only [simonSlicePoint,physicalAnnularHeight_spineRescale hc,physicalAnnularGauge_spineRescale hc]
  simp only [spineRescale,Prod.smul_mk,Prod.mk_add_mk,ContinuousMap.smul_apply,map_smul,smul_add,smul_smul]
  congr 1
  abel

private theorem smul_mem_annularSolid {ρ : ℝ} (hρ : 0 < ρ) {X : Vec d × Vec n}
    (h : X ∈ annularSolid 1) : ρ • X ∈ annularSolid ρ := by
  change 1/2 < ‖X.1‖ ∧ ‖X.1‖ < 2*1 ∧ ‖X.2‖ < 2*1 at h
  change ρ/2 < ‖ρ • X.1‖ ∧ ‖ρ • X.1‖ < 2*ρ ∧ ‖ρ • X.2‖ < 2*ρ
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hρ.le]
  exact ⟨by linarith only [mul_lt_mul_of_pos_left h.1 hρ],
    by linarith only [mul_lt_mul_of_pos_left h.2.1 hρ],
    by linarith only [mul_lt_mul_of_pos_left h.2.2 hρ]⟩

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η δ E : ℝ} {c : Point n}

set_option cleanup.letToHave false in
/-- Every reconstructed point of a solved patch in the physical overlap ball
lies in the regular support. This forward inclusion uses the small roots of the
chosen solution without any reverse coverage assumption. -/
theorem SolvedSimonAnnulus.slicePoint_mem_regular
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E)
    (hc : 0 < c.1) (hδ : δ ≤ 1) (hη : η ≤ δ/64)
    (hL : ‖spineRotationCLM (fderiv ℝ Φ c.2) - 1‖ ≤ 1/32)
    {p : Point n} (hp : p ∈ physicalAnnularBaseBall c) (θ : Γ) :
    simonSlicePoint v (physicalAnnularHeight c u.normal) (physicalAnnularGauge c (Φ c.2) u.gauge) p θ ∈
      splitCoords d n '' regularSet (k+n) (weight M).support := by
  rw [← image_spineRescale_unitBaseBall hc] at hp
  obtain ⟨e,he,rfl⟩ := hp
  rw [simonSlicePoint_spineRescale _ _ _ _ hc.ne']
  obtain ⟨s,φ,hz,hroot⟩ := (u.solved e (closedBall_subset_unitAnnulusNormalizedBase n
    (ball_subset_closedBall he))).roots θ
  have hη' : η ≤ 1/64 := by linarith only [hη,hδ]
  have hr : |e.1-1| < 1/8 ∧ ‖e.2‖ < 1/8 := by
    simpa only [mem_ball,Prod.dist_eq,Real.dist_eq,dist_zero_right,max_lt_iff] using he
  have hs : |s-e.1| < η := (le_max_left (dist s e.1) _).trans_lt hz
  have hbase : (s,φ,e.2) ∈ witnessParameterRegion Γ n 2 := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · linarith only [(abs_lt.mp hs).1,(abs_lt.mp hr.1).1,hη']
    · linarith only [(abs_lt.mp hs).2,(abs_lt.mp hr.1).2,hη']
    · linarith only [hr.2]
  let X := unitAnnulusHorizontalGraph u.horizontal (s,φ,e.2)
  have heq : X = simonSlicePoint v u.normal u.gauge e θ := Prod.ext (sub_eq_zero.mp hroot.2) rfl
  rw [← heq]
  apply (u.patch.2.1 _ hbase).2
  have hsolid : inverseSpineRotation (fderiv ℝ Φ c.2) X ∈ annularSolid 1 := by
    simpa only [zero_add,one_smul,Prod.mk_zero_zero] using
      inverseSpineRotation_mem_annularSolid_of_horizontal_overlap (u := u.horizontal) (s := s)
        (φ := φ) (θ := θ) (a := (0 : Vec d)) (b := (0 : Vec n)) (L := fderiv ℝ Φ c.2) hsphere
        (c := 1) one_pos (by norm_num) he (by simpa using he) hη' hz (by simp)
        ((u.small _ hbase).trans (by linarith only [hδ])) hL
  change inverseSpineRotation _ (((Φ c.2,c.2) + c.1 • X) - (Φ c.2,c.2)) ∈ annularSolid c.1
  rw [add_sub_cancel_left,← inverseSpineRotationCLM_apply,map_smul,inverseSpineRotationCLM_apply]
  exact smul_mem_annularSolid hc hsolid

end

end Schauder.Analyticity
