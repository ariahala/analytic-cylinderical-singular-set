import Schauder.Geometry.Sphere.Spectral.HmHighHilbertBasis
import Schauder.Geometry.Sphere.Sobolev.HmSobolevRestriction

/-! The shifted harmonic-map graph is closed and acts diagonally on
the coefficients of the complete high tangent eigenbasis. -/

namespace Schauder

open scoped InnerProductSpace

/-- The chart equation only uses the stored jets through order two and the
value component of its image. -/
theorem has_hm_angular_image_iff_lower_orders
    (P : LinkAtlas 2 hmSphere) {s : ℕ} (u : HmSobolev P (s + 2)) (v : HmSobolev P s) :
    has_hm_angular_image P u v ↔ has_hm_angular_image P (s := 0)
      (lowerHmSobolevCLM P (show 2 ≤ s + 2 by omega) u)
      (lowerHmSobolevCLM P (Nat.zero_le s) v) := by
  have component_eq {t m : ℕ} (h : t ≤ m) (w : HmSobolev P m)
      (j : ℕ) (hj : j ≤ t) (i : Fin P.count) (a : Fin j → Fin 3) :
      hmJetComponent P (lowerHmSobolevCLM P h w).val j hj i a =
        hmJetComponent P w.val j (hj.trans h) i a := by
    rw [lowerHmSobolevCLM_val]
    rfl
  have hinput := fun i : Fin P.count =>
    component_eq (show 2 ≤ s + 2 by omega) u 0 (Nat.zero_le 2) i Fin.elim0
  have hsecond := fun (i : Fin P.count) (a : Fin 3) =>
    component_eq (show 2 ≤ s + 2 by omega) u 2 (le_refl 2) i (fun _ => a)
  have houtput := fun i : Fin P.count =>
    component_eq (Nat.zero_le s) v 0 (le_refl 0) i Fin.elim0
  simp only [has_hm_angular_image, hinput, hsecond, houtput]

/-- The chart equation defines a closed graph at every pair of the required
Sobolev orders. -/
theorem isClosed_hmAngularGraph (P : LinkAtlas 2 hmSphere) (s : ℕ) :
    IsClosed {uv : HmSobolev P (s + 2) × HmSobolev P s |
      has_hm_angular_image P uv.1 uv.2} := by
  obtain ⟨T, hT, _⟩ := P.exists_hmSymmetricShiftedTraceValueCLM
  let L := lowerHmSobolevCLM P (show 2 ≤ s + 2 by omega)
  let R := lowerHmSobolevCLM P (Nat.zero_le s)
  let incl (u : HmSobolev P 2) : ↥(hmTangentSobolevSubspace P 2) := ⟨u.val, u.property.1⟩
  have hIncl : Continuous incl := continuous_subtype_val.subtype_mk fun u => u.property.1
  have hEq : {uv : HmSobolev P (s + 2) × HmSobolev P s | has_hm_angular_image P uv.1 uv.2} =
      {uv | T (incl (L uv.1)) = (R uv.2).val} := by
    ext uv
    exact (has_hm_angular_image_iff_lower_orders P uv.1 uv.2).trans
      (has_hm_angular_image_zero_iff_trace_eq P T hT (L uv.1) (R uv.2))
  rw [hEq]
  exact isClosed_eq (T.continuous.comp (hIncl.comp (L.continuous.comp continuous_fst)))
    (continuous_subtype_val.comp (R.continuous.comp continuous_snd))

/-- The angular graph at base order is symmetric in the value inner product. -/
theorem inner_hmAngularImage_zero_symm (P : LinkAtlas 2 hmSphere)
    {u w : HmSobolev P 2} {v z : HmSobolev P 0}
    (huv : has_hm_angular_image P (s := 0) u v)
    (hwz : has_hm_angular_image P (s := 0) w z) :
    ⟪v.val, hmLowerJet P (Nat.zero_le 2) w.val⟫_ℝ =
      ⟪hmLowerJet P (Nat.zero_le 2) u.val, z.val⟫_ℝ := by
  obtain ⟨T, hT, hSymm⟩ := P.exists_hmSymmetricShiftedTraceValueCLM
  have h := hSymm ⟨u.val, u.property.1⟩ ⟨w.val, w.property.1⟩
  rw [(has_hm_angular_image_zero_iff_trace_eq P T hT u v).mp huv,
    (has_hm_angular_image_zero_iff_trace_eq P T hT w z).mp hwz] at h
  exact h

/-- A graph image multiplies each unweighted value coefficient by the
shifted eigenvalue. -/
theorem inner_hmAngularImage_of_eigenjet (P : LinkAtlas 2 hmSphere) {s : ℕ}
    {u : HmSobolev P (s + 2)} {v : HmSobolev P s}
    (huv : has_hm_angular_image P u v)
    {b : HmSobolev P 0} {μ : ℝ} (hb : b ∈ hmHighEigenjets P μ) :
    ⟪b.val, hmLowerJet P (Nat.zero_le s) v.val⟫_ℝ =
      μ * ⟪b.val, hmLowerJet P (Nat.zero_le (s + 2)) u.val⟫_ℝ := by
  obtain ⟨w, hvalue, hbGraph⟩ := hb
  have h := inner_hmAngularImage_zero_symm P hbGraph
    ((has_hm_angular_image_iff_lower_orders P u v).mp huv)
  rw [hvalue, lowerHmSobolevCLM_val, lowerHmSobolevCLM_val, hmLowerJet_lowerHmLowerJet] at h
  change ⟪μ • b.val, hmLowerJet P (Nat.zero_le (s + 2)) u.val⟫_ℝ = _ at h
  rw [real_inner_smul_left] at h
  exact h.symm

end Schauder
