import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalSlice
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceCompetitor

/-! # Intrinsic uniqueness of the physical slice -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Intrinsic normalization, size and support conditions at one physical base
point. Each normal is tested in the fixed reference fiber. -/
def AdmissiblePhysicalSliceAt (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (S : Set (Vec d × Vec n)) (Φ : Vec n → Vec d)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (μ : ℝ) (p : Point n)
    (W : C(Γ,Vec d)) (g : Vec d × ↥(linkDegreeOneSubspace A k)) : Prop :=
  ‖g.1 - Φ p.2‖ / p.1 ≤ μ ∧ ‖g.2‖ ≤ μ ∧ ‖p.1⁻¹ • W‖ ≤ μ ∧
    (∀ θ, W θ ∈ sphericalNormalFiber Γ θ) ∧
    unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A W) = 0 ∧
    ∀ θ, simonSlicePoint v (fun _ => W) (fun _ => g) p θ ∈ S

/-- Geometric admissibility of a competing triple in physical coordinates.
The center and normal height are small relative to the current radius. The
normal is in the reference normal fiber, its gauge moments vanish, and every
reconstructed point belongs to the support. -/
def AdmissibleSmallPhysicalSlice (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (τ μ : ℝ)
    (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × ↥(linkDegreeOneSubspace A k)) : Prop :=
  ∀ p ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ,
    AdmissiblePhysicalSliceAt A hsphere k (splitCoords d n '' (weight M).support) Φ v μ p (V p) (G p)

/-- Every sufficiently small geometrically admissible triple agrees with the
selected physical slice throughout the punctured base. -/
def SimonPhysicalSlice.UniqueSmallSlice
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) : Prop :=
  ∃ μ > 0, ∀ (V : Point n → C(Γ,Vec d))
      (G : Point n → Vec d × ↥(linkDegreeOneSubspace A k)),
    AdmissibleSmallPhysicalSlice A hsphere k M Φ v τ μ V G →
    EqOn V P.height (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ∧
    EqOn G P.gauge (Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ)

/-- Pointwise uniqueness with one specified dimensionless cutoff. -/
def SimonPhysicalSlice.UniqueAtScale
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (μ : ℝ) : Prop :=
  ∀ p : SimonAnnularCenter n τ, ∀ (W : C(Γ,Vec d)) (g : Vec d × ↥(linkDegreeOneSubspace A k)),
    AdmissiblePhysicalSliceAt A hsphere k (splitCoords d n '' (weight M).support) Φ v μ p.val W g →
      W = P.height p.val ∧ g = P.gauge p.val

set_option cleanup.letToHave false in
set_option maxHeartbeats 900000 in
/-- The uniqueness scale depends only on the prescribed radii of the annular
solve and the model constants. -/
theorem SimonPhysicalSlice.uniqueAtScale_of_solvedCharts
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (hR : 0 < R)
    (D : AnnularChartCover A) {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (hModel : SimonSliceEmbeddingModelBounds D v r K)
    {η δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hlocal : P.HasSolvedChartsAt η δ) :
    P.UniqueAtScale (min R (min r ((δ/64)/(K+3)))) := by
  let μ := min R (min r ((δ/64)/(K+3)))
  intro c W g₀ h
  let p := c.val
  have hp := c.property
  let V : Point n → C(Γ,Vec d) := fun _ => W
  let G : Point n → Vec d × ↥(linkDegreeOneSubspace A k) := fun _ => g₀
  let e : Point n := (1,0)
  let g := (p.1⁻¹ • ((G p).1 - Φ p.2), (G p).2)
  let w := p.1⁻¹ • V p
  obtain ⟨ha,hβ,hw,hn,hm,hS⟩ := h
  obtain ⟨u,hu,hrot,hVeq,hGeq⟩ := hlocal c
  have hrp : 0 < p.1 := hp.1.1
  have hg : ‖g‖ ≤ μ := by
    rw [Prod.norm_def,max_le_iff]
    refine ⟨?_,hβ⟩
    change ‖p.1⁻¹ • ((G p).1 - Φ p.2)‖ ≤ μ
    simpa only [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hrp.le),inv_mul_eq_div] using ha
  have hn' (θ : Γ) : w θ ∈ sphericalNormalFiber Γ θ := by
    change p.1⁻¹ • V p θ ∈ sphericalNormalFiber Γ θ
    exact (sphericalNormalFiber Γ θ).smul_mem _ (hn θ)
  have hm' : unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A w) = 0 :=
    (unitAnnulusGaugeMoments_similarity_zero_iff A hsphere k
      (inv_ne_zero hrp.ne') (V p)).2 hm
  have he : spineRescale p.2 p.1 e = p := by
    simp only [spineRescale,e,mul_one,smul_zero,add_zero,Prod.eta]
  have hheightEval (f : Point n → C(Γ,Vec d)) : physicalAnnularHeight p f p = p.1 • f e := by
    calc
      _ = physicalAnnularHeight p f (spineRescale p.2 p.1 e) :=
        congrArg (physicalAnnularHeight p f) he.symm
      _ = _ := physicalAnnularHeight_spineRescale hrp.ne' f e
  have hgaugeEval (f : Point n → Vec d × ↥(linkDegreeOneSubspace A k)) :
      physicalAnnularGauge p (Φ p.2) f p = (Φ p.2+p.1 • (f e).1,(f e).2) := by
    calc
      _ = physicalAnnularGauge p (Φ p.2) f (spineRescale p.2 p.1 e) :=
        congrArg (physicalAnnularGauge p (Φ p.2) f) he.symm
      _ = _ := physicalAnnularGauge_spineRescale hrp.ne' (Φ p.2) f e
  have hVphys : physicalAnnularHeight p (fun _ => w) p = V p := by
    rw [hheightEval]
    exact smul_inv_smul₀ hrp.ne' _
  have hGphys : physicalAnnularGauge p (Φ p.2) (fun _ => g) p = G p := by
    rw [hgaugeEval]
    apply Prod.ext
    · change Φ p.2 + p.1 • (p.1⁻¹ • ((G p).1 - Φ p.2)) = (G p).1
      rw [smul_inv_smul₀ hrp.ne',add_comm,sub_add_cancel]
    · rfl
  have hS' (θ : Γ) : (Φ p.2,p.2) + p.1 • simonSlicePoint v (fun _ => w) (fun _ => g) e θ ∈
      splitCoords d n '' (weight M).support := by
    rw [← simonSlicePoint_spineRescale v (fun _ => w) (fun _ => g) (Φ p.2) hrp.ne' e θ, he]
    simpa only [simonSlicePoint,hVphys,hGphys] using hS θ
  obtain ⟨hgactual,hwactual⟩ := u.eq_of_supported_competitor_of_modelBounds
    hu hrp hR hδ hδ₁ hrot D hr hK hModel g w hg hw hn' hm' hS'
  have hpBall : p ∈ physicalAnnularBaseBall c.val := mem_ball_self (div_pos hrp (by norm_num))
  constructor
  · calc
      V p = physicalAnnularHeight p (fun _ => w) p := hVphys.symm
      _ = physicalAnnularHeight p u.normal p := by rw [hheightEval,hheightEval,hwactual]
      _ = P.height p := (hVeq hpBall).symm
  · calc
      G p = physicalAnnularGauge p (Φ p.2) (fun _ => g) p := hGphys.symm
      _ = physicalAnnularGauge p (Φ p.2) u.gauge p := by rw [hgaugeEval,hgaugeEval,hgactual]
      _ = P.gauge p := (hGeq hpBall).symm

/-- Every realized physical field has a positive uniform cutoff for comparison
on all of its annuli. -/
theorem SimonPhysicalSlice.uniqueSmallSliceAt
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (hR : 0 < R)
    (D : AnnularChartCover A) {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (hModel : SimonSliceEmbeddingModelBounds D v r K) :
    ∃ μ > 0, ∀ p : SimonAnnularCenter n τ, ∀ (W : C(Γ,Vec d)) (g : Vec d × ↥(linkDegreeOneSubspace A k)),
      AdmissiblePhysicalSliceAt A hsphere k (splitCoords d n '' (weight M).support) Φ v μ p.val W g →
        W = P.height p.val ∧ g = P.gauge p.val := by
  obtain ⟨η,δ,hδ,hδ₁,hlocal⟩ := P.local_solutions
  refine ⟨min R (min r ((δ/64)/(K+3))),lt_min hR (lt_min hr (div_pos (by positivity) (by linarith only [hK]))),?_⟩
  exact P.uniqueAtScale_of_solvedCharts hR D hr hK hModel hδ hδ₁ (η := η) hlocal

/-- Uniform pointwise uniqueness gives agreement of arbitrary admissible
physical fields throughout the punctured base. -/
theorem SimonPhysicalSlice.uniqueSmallSlice
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (hR : 0 < R)
    (D : AnnularChartCover A) {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (hModel : SimonSliceEmbeddingModelBounds D v r K) :
    P.UniqueSmallSlice := by
  obtain ⟨μ,hμ,h⟩ := P.uniqueSmallSliceAt hR D hr hK hModel
  refine ⟨μ,hμ,?_⟩
  intro V G hVG
  exact ⟨fun p hp => (h ⟨p,hp⟩ (V p) (G p) (hVG p hp)).1,
    fun p hp => (h ⟨p,hp⟩ (V p) (G p) (hVG p hp)).2⟩

end Schauder.Analyticity
