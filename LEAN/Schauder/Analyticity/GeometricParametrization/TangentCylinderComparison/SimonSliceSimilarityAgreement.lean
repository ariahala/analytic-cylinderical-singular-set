import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceCompetitorGlobal
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialHighProjection

/-! # Similarity covariance of the unique physical slice on corresponding domains -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

omit [CompactSpace Γ] in
/-- Physical points transform with the center, spine and normal height. -/
theorem simonSlicePoint_similarityAt
    (a : Vec d) (y : Vec n) (ρ : ℝ) (p : Point n)
    (W : C(Γ,Vec d)) (g : Vec d × ↥(linkDegreeOneSubspace A k)) (θ : Γ) :
    simonSlicePoint v (fun _ => ρ • W) (fun _ => (a+ρ • g.1,g.2)) (spineRescale y ρ p) θ =
      (a,y) + ρ • simonSlicePoint v (fun _ => W) (fun _ => g) p θ := by
  apply Prod.ext
  · simp only [simonSlicePoint,spineRescale,Prod.fst_add,Prod.smul_fst,ContinuousMap.smul_apply,map_smul,smul_add,smul_smul]
    abel
  · rfl

/-- A translation and positive dilation preserve every intrinsic normalization
and size condition when the support points and the spine correspond. -/
theorem AdmissiblePhysicalSliceAt.similarity
    {S S' : Set (Vec d × Vec n)} {Φ Φ' : Vec n → Vec d} {p : Point n} {μ : ℝ}
    {W : C(Γ,Vec d)} {g : Vec d × ↥(linkDegreeOneSubspace A k)}
    (h : AdmissiblePhysicalSliceAt A hsphere k S Φ v μ p W g)
    (a : Vec d) (y : Vec n) {ρ : ℝ} (hρ : 0 < ρ)
    (hΦ : Φ' (y+ρ • p.2) = a+ρ • Φ p.2)
    (hS : ∀ θ, (a,y)+ρ • simonSlicePoint v (fun _ => W) (fun _ => g) p θ ∈ S') :
    AdmissiblePhysicalSliceAt A hsphere k S' Φ' v μ (spineRescale y ρ p)
      (ρ • W) (a+ρ • g.1,g.2) := by
  obtain ⟨ha,hb,hw,hn,hm,_⟩ := h
  refine ⟨?_,hb,?_,fun θ => (sphericalNormalFiber Γ θ).smul_mem _ (hn θ),?_,?_⟩
  · change ‖a+ρ • g.1-Φ' (y+ρ • p.2)‖/(ρ*p.1) ≤ μ
    simpa only [hΦ,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hρ.le,
      mul_div_mul_left _ _ hρ.ne'] using ha
  · change ‖(ρ*p.1)⁻¹ • (ρ • W)‖ ≤ μ
    simpa only [mul_inv_rev,smul_smul,mul_assoc,inv_mul_cancel₀ hρ.ne',mul_one] using hw
  · exact (unitAnnulusGaugeMoments_similarity_zero_iff A hsphere k hρ.ne' W).2 hm
  · intro θ
    rw [simonSlicePoint_similarityAt]
    exact hS θ

variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The solved slice satisfies the intrinsic point conditions with every
threshold that bounds its three dimensionless sizes. -/
theorem SimonPhysicalSlice.admissibleAt
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (p : SimonAnnularCenter n τ) {μ : ℝ}
    (ha : ‖(P.gauge p.val).1-Φ p.val.2‖/p.val.1 ≤ μ)
    (hb : ‖(P.gauge p.val).2‖ ≤ μ) (hw : ‖P.dividedHeight p.val‖ ≤ μ) :
    AdmissiblePhysicalSliceAt A hsphere k (splitCoords d n '' (weight M).support) Φ v μ
      p.val (P.height p.val) (P.gauge p.val) := by
  obtain ⟨hn,hm⟩ := P.dividedHeight_normalized p
  have hr := p.property.1.1.ne'
  refine ⟨ha,hb,hw,?_,?_,?_⟩
  · intro θ
    exact ((sphericalNormalFiber Γ θ).smul_mem_iff (inv_ne_zero hr)).mp (hn θ)
  · exact (unitAnnulusGaugeMoments_similarity_zero_iff A hsphere k
      (inv_ne_zero hr) (P.height p.val)).1 hm
  · intro θ
    obtain ⟨x,hx,he⟩ := P.regular_image p p.val
      (mem_ball_self (div_pos p.property.1.1 (by norm_num))) θ
    exact ⟨x,hx.choose,he⟩

/-- The selected slice belongs to and is unique in this fixed admissible class.
The same cutoff can be used for different surfaces and scales. -/
structure SimonPhysicalSlice.IsCanonicalAtScale
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (μ : ℝ) : Prop where
  admissible : ∀ p : SimonAnnularCenter n τ, AdmissiblePhysicalSliceAt A hsphere k
    (splitCoords d n '' (weight M).support) Φ v μ p.val (P.height p.val) (P.gauge p.val)
  unique : P.UniqueAtScale μ

/-- Canonical fields with matching spines and supports commute with translation
and positive dilation on all corresponding base points, even on subdomains. -/
theorem SimonPhysicalSlice.IsCanonicalAtScale.similarity
    {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q} {μ : ℝ}
    (hP : P.IsCanonicalAtScale μ)
    {M' : VarifoldMeasure (d+n)} {Φ' : Vec n → Vec d} {b' : Vec n → chart.domain}
    {bounds' : ℕ → ℝ → ℝ} {σ' τ' ε' R' C' : ℝ} {Cs' : ℕ → ℝ}
    {q' : ball (0 : Vec n) τ' → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
    {P' : SimonPhysicalSlice chart hsphere M' Φ' b' v bounds' σ' τ' ε' R' C' Cs' q'}
    (hP' : P'.IsCanonicalAtScale μ) (a : Vec d) (y : Vec n) {ρ : ℝ} (hρ : 0 < ρ)
    (hS : MapsTo (fun z => (a,y)+ρ • z) (splitCoords d n '' (weight M).support)
      (splitCoords d n '' (weight M').support))
    (p : SimonAnnularCenter n τ) (p' : SimonAnnularCenter n τ')
    (hbase : p'.val = spineRescale y ρ p.val) (hΦ : Φ' p'.val.2 = a+ρ • Φ p.val.2) :
    P'.height p'.val = ρ • P.height p.val ∧
      P'.gauge p'.val = (a+ρ • (P.gauge p.val).1,(P.gauge p.val).2) := by
  have hp := hP.admissible p
  have h := hp.similarity a y hρ (Φ' := Φ') (by simpa only [hbase,spineRescale] using hΦ) (fun θ => hS (hp.2.2.2.2.2 θ))
  obtain ⟨hh,hg⟩ := hP'.unique p' _ _ (by simpa only [hbase] using h)
  exact ⟨hh.symm,hg.symm⟩

/-- On corresponding subdomains every sufficiently small reconstructed slice
is carried to the unique target slice by the physical similarity. Only the
image of the source patch in the target support is needed. -/
theorem SimonPhysicalSlice.similarity_agreement
    {M' : VarifoldMeasure (d+n)} {Φ' : Vec n → Vec d} {b' : Vec n → chart.domain}
    {bounds' : ℕ → ℝ → ℝ} {σ' τ' ε' R' C' : ℝ} {Cs' : ℕ → ℝ}
    {q' : ball (0 : Vec n) τ' → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
    (P' : SimonPhysicalSlice chart hsphere M' Φ' b' v bounds' σ' τ' ε' R' C' Cs' q') (hR : 0 < R')
    (D : AnnularChartCover A) {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (hmodel : SimonSliceEmbeddingModelBounds D v r K) :
    ∃ μ > 0, ∀ (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
      (a : Vec d) (y : Vec n) (ρ : ℝ), 0 < ρ →
      ∀ (p : SimonAnnularCenter n τ) (p' : SimonAnnularCenter n τ'),
      p'.val = spineRescale y ρ p.val → Φ' p'.val.2 = a+ρ • Φ p.val.2 →
      MapsTo (fun z => (a,y)+ρ • z) (splitCoords d n '' (weight M).support)
        (splitCoords d n '' (weight M').support) →
      ‖(P.gauge p.val).1-Φ p.val.2‖/p.val.1 ≤ μ → ‖(P.gauge p.val).2‖ ≤ μ →
      ‖P.dividedHeight p.val‖ ≤ μ →
      P'.height p'.val = ρ • P.height p.val ∧
        P'.gauge p'.val = (a+ρ • (P.gauge p.val).1,(P.gauge p.val).2) := by
  obtain ⟨μ,hμ,hu⟩ := P'.uniqueSmallSliceAt hR D hr hK hmodel
  refine ⟨μ,hμ,?_⟩
  intro P a y ρ hρ p p' hbase hΦ hS ha hb hw
  have hp := P.admissibleAt p ha hb hw
  have h := hp.similarity a y hρ (Φ' := Φ') (by simpa only [hbase,spineRescale] using hΦ) (fun θ => hS (hp.2.2.2.2.2 θ))
  obtain ⟨hh,hg⟩ := hu p' _ _ (by simpa only [hbase] using h)
  exact ⟨hh.symm,hg.symm⟩

end Schauder.Analyticity
