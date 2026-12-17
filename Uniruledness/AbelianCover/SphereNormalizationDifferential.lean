import Uniruledness.AbelianCover.SmoothSphereNormalization
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! The derivative of radial normalization at a unit vector is a
retraction onto the sphere tangent space, with the radial line as
its exact kernel. -/

namespace Uniruledness.AbelianCover

open Function InnerProductSpace Metric Set Submodule
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private abbrev Sphere (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

/-- Normalization is constant along positive rays. -/
theorem sphereNormalize_pos_smul (p q : Sphere E) {t : ℝ} (ht : 0 < t) :
    sphereNormalize p (t • q.val) = q := by
  have hn : ‖t • q.val‖ = t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_eq_of_mem_sphere q, mul_one]
  have hNZ : t • q.val ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hn]
    exact ht.ne'
  apply Subtype.ext
  simp [sphereNormalize, hNZ, hn, smul_smul, inv_mul_cancel₀ ht.ne']

variable [FiniteDimensional ℝ E] {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]

/-- The derivative of radial normalization, evaluated at a unit
vector and regarded as a map onto its tangent space. -/
def sphereTangentRetraction (p q : Sphere E) : E →L[ℝ] TangentSpace (𝓡 m) q :=
  mfderiv 𝓘(ℝ, E) (𝓡 m) (sphereNormalize p) q.val

/-- Radial normalization retracts the differential of sphere inclusion. -/
theorem sphereTangentRetraction_comp_inclusion (p q : Sphere E) :
    (sphereTangentRetraction (m := m) p q).comp
      (mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : Sphere E → E) q) = ContinuousLinearMap.id ℝ _ := by
  have hNorm := sphereNormalize_contMDiffAt (m := m) p (ne_zero_of_mem_unit_sphere q)
  have hIncl := (contMDiff_coe_sphere (E := E) (n := m) (m := ∞)).contMDiffAt (x := q)
  have hComp := mfderiv_comp q (hNorm.mdifferentiableAt (by simp)) (hIncl.mdifferentiableAt (by simp))
  have hId : sphereNormalize p ∘ ((↑) : Sphere E → E) = id := funext (sphereNormalize_of_mem p)
  rw [hId, mfderiv_id] at hComp
  exact hComp.symm

/-- The radial direction vanishes under the derivative of normalization. -/
theorem sphereTangentRetraction_apply_radial (p q : Sphere E) :
    sphereTangentRetraction (m := m) p q q.val = 0 := by
  let l : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight q.val
  have hOne : l 1 = q.val := one_smul ℝ _
  have hEq : sphereNormalize p ∘ l =ᶠ[𝓝 (1 : ℝ)] (fun _ => q) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact sphereNormalize_pos_smul p q ht
  have hNorm : ContMDiffAt 𝓘(ℝ, E) (𝓡 m) ∞ (sphereNormalize p) (l 1) :=
    hOne.symm ▸ sphereNormalize_contMDiffAt p (ne_zero_of_mem_unit_sphere q)
  have hComp := mfderiv_comp (1 : ℝ) (hNorm.mdifferentiableAt (by simp))
    (l.differentiable.differentiableAt.mdifferentiableAt)
  rw [hEq.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv, l.fderiv] at hComp
  have h := DFunLike.congr_fun hComp (1 : ℝ)
  change 0 = (mfderiv 𝓘(ℝ, E) (𝓡 m) (sphereNormalize p) (l 1)) (l 1) at h
  rw [hOne] at h
  exact h.symm

/-- Every tangent vector is in the image of the derivative of radial
normalization. -/
theorem sphereTangentRetraction_surjective (p q : Sphere E) :
    Surjective (sphereTangentRetraction (m := m) p q) := by
  intro v
  exact ⟨mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : Sphere E → E) q v,
    DFunLike.congr_fun (sphereTangentRetraction_comp_inclusion (m := m) p q) v⟩

/-- The exact kernel of the tangent retraction is the radial line. -/
theorem sphereTangentRetraction_ker (p q : Sphere E) :
    (sphereTangentRetraction (m := m) p q).toLinearMap.ker = (ℝ ∙ q.val) := by
  let D := sphereTangentRetraction (m := m) p q
  let C := mfderiv (𝓡 m) 𝓘(ℝ, E) ((↑) : Sphere E → E) q
  apply le_antisymm
  · intro x hx
    let w := x - ⟪q.val, x⟫_ℝ • q.val
    have hwOrth : w ∈ (ℝ ∙ q.val)ᗮ := by
      apply mem_orthogonal_singleton_iff_inner_right.mpr
      change ⟪q.val, x - ⟪q.val, x⟫_ℝ • q.val⟫_ℝ = 0
      rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere q,
        one_pow, mul_one, sub_self]
    have hwRange : w ∈ C.toLinearMap.range := by
      change w ∈ C.range
      rwa [show C.range = (ℝ ∙ q.val)ᗮ from range_mfderiv_coe_sphere q]
    obtain ⟨v, hv⟩ := hwRange
    have hD : D w = 0 := by
      change D (x - ⟪q.val, x⟫_ℝ • q.val) = 0
      rw [map_sub, map_smul, show D x = 0 from hx, sphereTangentRetraction_apply_radial]
      simp
    have hv₀ : v = 0 := by
      have h := DFunLike.congr_fun (sphereTangentRetraction_comp_inclusion (m := m) p q) v
      change D (C v) = v at h
      rw [show C v = w from hv, hD] at h
      exact h.symm
    have hw₀ : w = 0 := by
      have hv' : C v = w := hv
      rw [hv₀, map_zero] at hv'
      exact hv'.symm
    exact mem_span_singleton.mpr ⟨⟪q.val, x⟫_ℝ, (sub_eq_zero.mp hw₀).symm⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨_, rfl⟩
    exact sphereTangentRetraction_apply_radial (m := m) p q

end

end Uniruledness.AbelianCover
