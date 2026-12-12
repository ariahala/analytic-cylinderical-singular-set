import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightTransportFrame

/-! # The height Euler equation in the normalized first jets -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The Fréchet height-jet perturbation, evaluated in the physical base and
angular coordinates, enters the normalized area density through exactly the
divided height, undivided base derivative, and divided angular derivative. -/
noncomputable def normalizedHeightJetArea (hk : k = l+1) (i : Fin A.count) (z : Vec (k+n))
    (a : Vec d) (G : Vec (k+n) →L[ℝ] Vec d) : ℝ :=
  let T := simonEuclideanChartCoords n hk
  let p := (T z).1
  let x := (T z).2
  let I := T.symm.toContinuousLinearMap
  let Gb := G.comp (I.comp (ContinuousLinearMap.inl ℝ (Point n) (Vec l)))
  let Ga := G.comp (I.comp (ContinuousLinearMap.inr ℝ (Point n) (Vec l)))
  p.1^l * simonSliceEuclideanJetDensity A v hk i x (P.gauge p).2
    (fderiv ℝ (fun y => (P.gauge y).1) p) (p.1 • fderiv ℝ (fun y => (P.gauge y).2) p)
    (P.dividedHeight p (A.param i x) + p.1⁻¹ • a)
    (fderiv ℝ (fun y => P.height y (A.param i x)) p + Gb)
    (fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x + p.1⁻¹ • Ga)

private theorem split_scaled_gradient (hk : k = l+1) (G : Vec (k+n) →L[ℝ] Vec d) (r : ℝ) (w : Vec (k+n)) :
    let T := simonEuclideanChartCoords n hk
    G (simonEuclideanAngularDilation n hk r w) = G (T.symm ((T w).1,0)) + r • G (T.symm (0,(T w).2)) := by
  intro T
  rw [← G.map_smul,← G.map_add,← T.symm.map_smul,← T.symm.map_add]
  apply congrArg G
  apply T.injective
  rw [T.apply_symm_apply,simonEuclideanChartCoords_angularDilation_apply]
  simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero,zero_add]
  rfl

private theorem add_heightFrame_slots {F : Type*} [AddCommGroup F]
    (a b c d e f g h i j k m : F) :
    ((a+b+c+d+e)+(f+g+h))+((i+j)+(k+m)) =
      (a+b+c+(d+i)+(e+k))+(f+(g+j)+(h+m)) := by abel

set_option maxHeartbeats 1100000 in
set_option cleanup.letToHave false in
/-- The normalized and unnormalized local height densities agree as functions
of all independent height jets, so their actual partial derivatives agree. -/
theorem transportedHeightJetArea_eq_normalized (hk : k = l+1) (i : Fin A.count)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i)
    (hb : (P.gauge (simonEuclideanChartCoords n hk z).1).2 ∈ U) (a : Vec d) (G : Vec (k+n) →L[ℝ] Vec d) :
    transportedHeightJetArea (P.euclideanLinkChart hk i) (P.heightTransportChart hk i) z a G =
      P.normalizedHeightJetArea hk i z a G := by
  let T := simonEuclideanChartCoords n hk
  let p := (T z).1
  let x := (T z).2
  let r := p.1
  let u := T.symm.toContinuousLinearMap
  let Gb := G.comp (u.comp (ContinuousLinearMap.inl ℝ (Point n) (Vec l)))
  let Ga := G.comp (u.comp (ContinuousLinearMap.inr ℝ (Point n) (Vec l)))
  let β := fun y => (P.gauge y).2
  let Q := P.dividedHeight p (A.param i x)
  let H := fderiv ℝ (fun y => P.height y (A.param i x)) p
  let V := fderiv ℝ (fun y => P.dividedHeight p (A.param i y)) x
  let L := fderiv ℝ (P.euclideanLinkChart hk i) z +
    ((fderiv ℝ (P.heightTransportChart hk i) z).flip a + (P.heightTransportChart hk i z).comp G)
  let dil := simonEuclideanAngularDilation n hk r⁻¹
  have hr : 0 < r := hz.1.1.1
  let frame := simonSliceEuclideanJetFrame A v hk i x (β p) (fderiv ℝ (fun y => (P.gauge y).1) p)
    (r • fderiv ℝ β p) (Q + r⁻¹ • a) (H + Gb) (V + r⁻¹ • Ga)
  have hframe : (fun j : Fin (k+n) => (L.comp dil) (EuclideanSpace.single j 1)) = frame := by
    funext j
    let w := EuclideanSpace.single j (1:ℝ)
    have h₀ := P.euclideanNormalizedDifferential_apply hk i hU hmodel hz hb w
    have hT := P.fderiv_heightTransportChart_angularDilation hk i hU hmodel hz hb a w
    change P.euclideanNormalizedDifferential hk i z w +
      ((fderiv ℝ (P.heightTransportChart hk i) z).flip a (dil w) + P.heightTransportChart hk i z (G (dil w))) = frame j
    rw [h₀,hT,show G (dil w) = Gb (T w).1 + r⁻¹ • Ga (T w).2 from split_scaled_gradient hk G r⁻¹ w]
    apply (splitCoords d n).injective
    simp only [frame,simonSliceEuclideanJetFrame,simonSliceBaseTangent,simonSliceAngularTangent,
      heightTransportChart,heightVariationTransport,ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe,map_add,ContinuousLinearEquiv.apply_symm_apply,Prod.mk_add_mk,
      add_zero,add_apply,smul_apply,map_smul]
    simp only [Prod.smul_mk,smul_zero,Prod.mk_add_mk,add_zero]
    refine Prod.ext ?_ rfl
    simp only [smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    exact add_heightFrame_slots _ _ _ _ _ _ _ _ _ _ _ _
  change regularChartJacobian L = r^l * Real.sqrt (Matrix.gram ℝ frame).det
  rw [regularChartJacobian_eq_angularNormalized hk L hr]
  change r^l * Real.sqrt (Matrix.gram ℝ (fun j => (L.comp dil) (EuclideanSpace.single j 1))).det = _
  rw [hframe]

variable {P} {D : AnnularChartCover A} {smallness distortion : ℝ}

/-- The actual normalized conical density satisfies the height Euler equation
after taking its partial derivatives in the value and full gradient slots.
The base and angular factors in these slots are the physical ones. -/
theorem EmbeddedRegularSlice.eulerLagrange_normalizedHeight (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) (i : Fin A.count)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (hmodel : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) {z : Vec (k+n)}
    (hz : z ∈ simonEuclideanChartSource A n τ hk i) (w : Vec d) :
    let e := P.normalizedHeightJetArea hk i
    ∑ j, chartPartial j (fun y => fderiv ℝ (fun G => e y 0 G) 0 (chartCoordinateVariation j w)) z =
      fderiv ℝ (fun a => e z a 0) 0 w := by
  intro e
  let e' := transportedHeightJetArea (P.euclideanLinkChart hk i) (P.heightTransportChart hk i)
  have he {x : Vec (k+n)} (hx : x ∈ simonEuclideanChartSource A n τ hk i) : e' x = e x :=
    funext fun a => funext fun G => P.transportedHeightJetArea_eq_normalized hk i hU hmodel hx (hb ⟨_,hx.1⟩) a G
  have heL := E.eulerLagrange_transportedHeight hM hk p₀ i hU hmodel hz (hb ⟨_,hz.1⟩) w
  change ∑ j, chartPartial j (fun y => fderiv ℝ (fun G => e' y 0 G) 0 (chartCoordinateVariation j w)) z =
    fderiv ℝ (fun a => e' z a 0) 0 w at heL
  rw [← he hz,← heL]
  apply Finset.sum_congr rfl
  intro j _
  have hnear : (fun y => fderiv ℝ (fun G => e y 0 G) 0 (chartCoordinateVariation j w)) =ᶠ[𝓝 z]
      fun y => fderiv ℝ (fun G => e' y 0 G) 0 (chartCoordinateVariation j w) := by
    filter_upwards [(isOpen_simonEuclideanChartSource A n τ hk i).mem_nhds hz] with y hy
    rw [he hy]
  exact congrArg (fun L : Vec (k+n) →L[ℝ] ℝ => L (EuclideanSpace.single j 1)) hnear.fderiv_eq

end SimonPhysicalSlice
end Schauder.Analyticity
