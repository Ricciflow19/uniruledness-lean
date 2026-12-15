import Mathlib.Geometry.Manifold.Instances.Sphere

/-! Smooth normalization to the unit sphere away from the zero vector. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Set TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normalize a vector when it is nonzero, with a chosen unit vector
to make the function total at zero. -/
def sphereNormalize (p : sphere (0 : E) 1) (x : E) : sphere (0 : E) 1 := by
  classical
  exact if hx : x = 0 then p else ⟨‖x‖⁻¹ • x, by
    have h := norm_pos_iff.mpr hx
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h),
      inv_mul_cancel₀ h.ne']⟩

@[simp]
theorem sphereNormalize_of_mem (p q : sphere (0 : E) 1) : sphereNormalize p q.1 = q := by
  classical
  have hq := mem_sphere_zero_iff_norm.mp q.2
  have hn := norm_ne_zero_iff.mp (hq ▸ one_ne_zero)
  apply Subtype.ext
  simp [sphereNormalize, dite_eq_right hn, hq]

/-- Normalization of a continuous family of nonzero vectors is
continuous. -/
theorem sphereNormalize_continuous_comp {X : Type*} [TopologicalSpace X]
    (p : sphere (0 : E) 1) {f : X → E} (hf : Continuous f) (hNZ : ∀ x, f x ≠ 0) :
    Continuous (fun x => sphereNormalize p (f x)) := by
  apply continuous_induced_rng.2
  have h : (fun x => (sphereNormalize p (f x)).val) = fun x => ‖f x‖⁻¹ • f x := by
    funext x
    simp [sphereNormalize, hNZ x]
  change Continuous (fun x => (sphereNormalize p (f x)).val)
  rw [h]
  exact (hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (hNZ x))).smul hf

set_option maxHeartbeats 2600000 in
/-- Normalization is smooth at every nonzero input. -/
theorem sphereNormalize_contMDiffAt [FiniteDimensional ℝ E]
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)] (p : sphere (0 : E) 1) {x : E} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, E) (𝓡 m) ∞ (sphereNormalize p) x := by
  classical
  let U : Opens E := ⟨{x | x ≠ 0}, isOpen_compl_singleton⟩
  have hVal : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : U → E) := contMDiff_subtype_val
  have hN : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun y : U => ‖y.1‖⁻¹ • y.1) := by
    intro y
    have h := (contDiffAt_norm ℝ (show y.1 ≠ 0 from y.2)).contMDiffAt.comp y (hVal y)
    exact (h.inv₀ (norm_ne_zero_iff.mpr y.2)).smul (hVal y)
  have hEq (y : U) : (sphereNormalize p y.1).1 = ‖y.1‖⁻¹ • y.1 := by
    unfold sphereNormalize
    rw [dite_eq_right (show y.1 ≠ 0 from y.2)]
  have hSm := hN.codRestrict_sphere (n := m) (fun y : U => (hEq y) ▸ (sphereNormalize p y.1).2)
  have hMap : ContMDiff 𝓘(ℝ, E) (𝓡 m) ∞ (fun y : U => sphereNormalize p y.1) :=
    hSm.congr fun y => Subtype.ext (hEq y)
  exact (contMDiffAt_subtype_iff (U := U) (x := ⟨x, hx⟩)).mp (hMap ⟨x, hx⟩)

end

end Uniruledness.AbelianCover
