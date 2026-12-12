import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonSliceRegularImage
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingModelBounds

/-! # Intrinsic uniqueness of a competitor on a solved Simon annulus -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η δ E : ℝ} {c : Point n}

omit [CompactSpace Γ] in
private theorem inverseSpineRotation_mem_annularSolid_of_near_direction
    {L : Vec n →L[ℝ] Vec d} (hL : ‖spineRotationCLM L - 1‖ ≤ 1/32)
    {X : Vec d × Vec n} {θ : Γ} (hθ : ‖θ.val‖ = 1)
    (hnear : dist X (θ.val, (0 : Vec n)) ≤ 1/64) :
    inverseSpineRotation L X ∈ annularSolid 1 := by
  let Q : Vec d × Vec n := (θ.val, 0)
  have hQ : ‖Q‖ = 1 := by simp [Q,Prod.norm_def,hθ]
  have hX : ‖X‖ ≤ 2 := by
    have h := (norm_sub_le_norm_sub_add_norm_sub X Q 0)
    rw [sub_zero,sub_zero,hQ,← dist_eq_norm] at h
    linarith only [h,hnear]
  have hpert := (norm_inverseSpineRotation_sub_le_of_rotation_small hL X).trans
    (div_le_div_of_nonneg_right hX (by norm_num : (0:ℝ) ≤ 16))
  have he : ‖inverseSpineRotation L X-Q‖ ≤ 2/16+1/64 :=
    (norm_sub_le_norm_sub_add_norm_sub _ X _).trans (add_le_add hpert (by rwa [← dist_eq_norm]))
  have hrad := (abs_norm_sub_norm_le (inverseSpineRotation L X).1 θ.val).trans
    ((norm_fst_le (inverseSpineRotation L X-Q)).trans he)
  have hax := (norm_snd_le (inverseSpineRotation L X-Q)).trans he
  rw [hθ] at hrad
  change ‖(inverseSpineRotation L X).2 - 0‖ ≤ _ at hax
  rw [sub_zero] at hax
  change 1/2 < ‖(inverseSpineRotation L X).1‖ ∧ ‖(inverseSpineRotation L X).1‖ < 2*1 ∧
    ‖(inverseSpineRotation L X).2‖ < 2*1
  exact ⟨by linarith only [(abs_le.mp hrad).1],
    by linarith only [(abs_le.mp hrad).2],by linarith only [hax]⟩

set_option cleanup.letToHave false in
/-- A supported, near-model competing slice gives roots in the uniqueness ball
of the same covered solved annulus. Its trial and moment equations determine
the center, label, and normal field. -/
theorem SolvedSimonAnnulus.eq_of_small_supported_competitor
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E)
    (hlocal : u.Localized) (hc : 0 < c.1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hrot : ‖spineRotationCLM (fderiv ℝ Φ c.2) - 1‖ ≤ 1/32)
    (g : Vec d × ↥(linkDegreeOneSubspace A k)) (w : C(Γ, Vec d))
    (hg : g ∈ closedBall 0 R)
    (hn : ∀ θ, w θ ∈ sphericalNormalFiber Γ θ)
    (hm : unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A w) = 0)
    (hw : ∀ θ, ‖w θ‖ ≤ δ/64)
    (hnear : ∀ θ, dist (simonSlicePoint v (fun _ => w) (fun _ => g) ((1,0) : Point n) θ)
      (θ.val,(0 : Vec n)) ≤ δ/64)
    (hS : ∀ θ, (Φ c.2,c.2) + c.1 • simonSlicePoint v (fun _ => w) (fun _ => g) ((1,0) : Point n) θ ∈
      splitCoords d n '' (weight M).support) :
    g = u.gauge (1,0) ∧ w = u.normal (1,0) := by
  let e : Point n := (1,0)
  let Θ := fun z : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v z.1) z.2
  let T := fun z : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v z.1) z.2
  have he : e ∈ unitAnnulusNormalizedBase n :=
    closedBall_subset_unitAnnulusNormalizedBase n (mem_closedBall_self (by norm_num))
  apply (u.solved e he).unique g hg w _ hm
  intro θ
  let X := simonSlicePoint v (fun _ => w) (fun _ => g) e θ
  have hnearX : dist X (θ.val,(0 : Vec n)) ≤ δ/64 := hnear θ
  have hSolid : inverseSpineRotation (fderiv ℝ Φ c.2) X ∈ annularSolid 1 :=
    inverseSpineRotation_mem_annularSolid_of_near_direction hrot (hsphere θ)
      (hnearX.trans (by linarith only [hδ₁]))
  obtain ⟨u₀,hImage,hCover⟩ := hlocal
  have hAx : ‖X.2‖ < 2 := by
    change ‖(0 : Vec n)‖ < 2
    rw [norm_zero]
    norm_num
  obtain ⟨⟨s,ω,y⟩, hs, hEq⟩ := mem_horizontalImage_of_mem_support_of_localized_graph
    hc hImage hCover (hS θ) hSolid hAx
  have hy' := congrArg (Prod.snd : Vec d × Vec n → Vec n) hEq
  have hy : y = 0 := hy'
  subst y
  have hSmall := u.small _ hs
  have hX : ‖X.1-θ.val‖ ≤ δ/64 :=
    (norm_fst_le (X-(θ.val,(0 : Vec n)))).trans (by rwa [← dist_eq_norm])
  have hEq' := congrArg (Prod.fst : Vec d × Vec n → Vec d) hEq
  change s • ω.val + u.horizontal (s,ω,0) = X.1 at hEq'
  have hCone : dist (s • ω.val) ((1 : ℝ) • θ.val) ≤ 2*(δ/64) := by
    rw [one_smul, dist_eq_norm]
    have hsplit : s • ω.val - (s • ω.val + u.horizontal (s,ω,0)) = -u.horizontal (s,ω,0) := by abel
    have h := norm_sub_le_norm_sub_add_norm_sub (s • ω.val)
      (s • ω.val + u.horizontal (s,ω,0)) θ.val
    rw [hsplit, norm_neg, hEq'] at h
    exact h.trans ((add_le_add hSmall hX).trans_eq (by ring))
  have hs₀ : 0 ≤ s := (show (0 : ℝ) ≤ 1/3 by norm_num).trans hs.1.1.le
  have hpolar := conePoint_polar_dist_le hsphere hs₀ (zero_le_one : (0 : ℝ) ≤ 1) ω θ
  refine ⟨s,ω,?_,hn θ,sub_eq_zero.mpr ?_⟩
  · change dist (s,ω,w θ) ((1,θ,0) : UnitAnnulusPhysicalRoot Γ) < δ
    rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff,dist_zero_right]
    refine ⟨hpolar.1.trans_lt (hCone.trans_lt ?_),?_,(hw θ).trans_lt ?_⟩
    · linarith only [hδ]
    · have hh := hpolar.2.trans (mul_le_mul_of_nonneg_left hCone (by norm_num))
      rw [one_mul] at hh
      exact hh.trans_lt (by linarith only [hδ])
    · linarith only [hδ]
  · change s • ω.val + u.horizontal (s,ω,0) =
      g.1 + (1 : ℝ) • Θ (g.2,θ) + T (g.2,θ) (w θ)
    exact hEq'

omit [CompactSpace Γ] in
/-- Small labels control the reconstruction direction and transport on the
whole link, by the model's bounds on the angular chart cover. -/
private theorem competitor_direction_transport_bounds
    (D : AnnularChartCover A) {r K : ℝ} (hModel : SimonSliceEmbeddingModelBounds D v r K)
    {β : ↥(linkDegreeOneSubspace A k)} (hβ : β ∈ closedBall 0 r) (θ : Γ) :
    ‖linkDirection (v β) θ - θ.val‖ ≤ K*‖β‖ ∧
      ‖linkPolarNormalTransportAt (v β) θ - 1‖ ≤ K*‖β‖ := by
  obtain ⟨j,z,hz,rfl⟩ := D.covers θ
  have hp : z ∈ closedBall (D.center j) (2*D.radius j) :=
    closedBall_subset_closedBall (by linarith only [(D.good j).1]) (ball_subset_closedBall hz)
  exact ⟨(hModel.direction j).value β hβ z hp,(hModel.transport j).value β hβ z hp⟩

set_option cleanup.letToHave false in
/-- An arbitrary supported competitor on this covered solved annulus agrees
with the actual slice at the unit center when its trial and residual normal
height are small and its gauge moments vanish. The model chart estimates
supply the needed near-model proximity of the reconstructed points. -/
theorem SolvedSimonAnnulus.eq_of_supported_competitor_of_modelBounds
    (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E)
    (hlocal : u.Localized) (hc : 0 < c.1) (hR : 0 < R) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hrot : ‖spineRotationCLM (fderiv ℝ Φ c.2) - 1‖ ≤ 1/32)
    (D : AnnularChartCover A) {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (hModel : SimonSliceEmbeddingModelBounds D v r K) :
    let μ := min R (min r ((δ/64)/(K+3)))
    ∀ (g : Vec d × ↥(linkDegreeOneSubspace A k)) (w : C(Γ, Vec d)),
      ‖g‖ ≤ μ → ‖w‖ ≤ μ →
      (∀ θ, w θ ∈ sphericalNormalFiber Γ θ) →
      unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A w) = 0 →
      (∀ θ, (Φ c.2,c.2) + c.1 • simonSlicePoint v (fun _ => w) (fun _ => g) ((1,0) : Point n) θ ∈
        splitCoords d n '' (weight M).support) →
      g = u.gauge (1,0) ∧ w = u.normal (1,0) := by
  intro μ
  have hK0 : 0 ≤ K := by linarith only [hK]
  have hK3 : 0 < K+3 := by linarith only [hK]
  have hμ : 0 < μ := lt_min hR (lt_min hr (div_pos (by positivity) hK3))
  have hμR : μ ≤ R := min_le_left _ _
  have hμr : μ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hμδ : μ ≤ (δ/64)/(K+3) := (min_le_right _ _).trans (min_le_right _ _)
  have hsum : (K+3)*μ ≤ δ/64 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK3).mp hμδ
  have hKμ : K*μ ≤ 1 :=
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by norm_num)) hμ.le).trans hsum).trans
      (by linarith only [hδ₁])
  have hsmall : μ ≤ δ/64 :=
    ((le_mul_of_one_le_left hμ.le (show 1 ≤ K+3 by linarith only [hK])).trans hsum)
  intro g w hg hw hn hm hS
  have ht : g ∈ closedBall 0 R := mem_closedBall_zero_iff.mpr (hg.trans hμR)
  have hβμ : ‖g.2‖ ≤ μ := (norm_snd_le g).trans hg
  have hβ : g.2 ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr (hβμ.trans hμr)
  have hnormal (θ : Γ) : ‖w θ‖ ≤ μ := (ContinuousMap.norm_coe_le_norm w θ).trans hw
  refine u.eq_of_small_supported_competitor hlocal hc hδ hδ₁ hrot g w ht hn hm
    (fun θ => (hnormal θ).trans hsmall) ?_ hS
  intro θ
  let T := linkPolarNormalTransportAt (v g.2) θ
  have hmodel := competitor_direction_transport_bounds D hModel hβ θ
  have hnormT : ‖T (w θ)‖ ≤ 2*μ := by
    have hT : ‖T - 1‖ ≤ 1 := (hmodel.2.trans (mul_le_mul_of_nonneg_left hβμ hK0)).trans hKμ
    have hTw : ‖(T-1) (w θ)‖ ≤ μ :=
      ((T-1).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans (hnormal θ))
    calc
      _ = ‖(T-1) (w θ) + w θ‖ := by simp only [sub_apply,one_apply_eq_self,sub_add_cancel]
      _ ≤ μ + μ := (norm_add_le _ _).trans (add_le_add hTw (hnormal θ))
      _ = _ := by ring
  change dist (g.1 + (1 : ℝ) • linkDirection (v g.2) θ + T (w θ), (0 : Vec n)) (θ.val,0) ≤ _
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_eq_norm,one_smul]
  have he : g.1 + linkDirection (v g.2) θ + T (w θ) - θ.val =
      g.1 + (linkDirection (v g.2) θ - θ.val) + T (w θ) := by abel
  rw [he]
  have ha : ‖g.1‖ ≤ μ := (norm_fst_le g).trans hg
  have hdir : ‖linkDirection (v g.2) θ-θ.val‖ ≤ K*μ :=
    hmodel.1.trans (mul_le_mul_of_nonneg_left hβμ hK0)
  calc
    _ ≤ (μ+K*μ)+2*μ := (norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add ha hdir)) hnormT)
    _ = (K+3)*μ := by ring
    _ ≤ _ := hsum

end Schauder.Analyticity
