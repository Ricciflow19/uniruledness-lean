import Uniruledness.AbelianCover.QuadraticMorseSurgery
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Split off the longitudinal coordinate of a radial
trajectory in a quadratic Morse chart. -/

namespace Uniruledness.AbelianCover

open Function
open scoped InnerProductSpace

noncomputable section

variable {E V : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The subspace perpendicular to a singled-out direction. -/
abbrev OrthogonalTo (v : V) := (ℝ ∙ v)ᗮ

private theorem norm_smul_axis_add_sq (v : V) (hv : ‖v‖ = 1) (t : ℝ) (w : OrthogonalTo v) :
    ‖t • v + (w : V)‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
  have hw : ⟪v, (w : V)⟫_ℝ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.mp w.property
  rw [norm_add_sq_real, real_inner_smul_left, hw, mul_zero, mul_zero, add_zero,
    norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
  rfl

/-- Orthogonal splitting along a fixed unit vector, with the
transverse coordinates in its perpendicular subspace. -/
def unitAxisLinearEquiv (v : V) (hv : ‖v‖ = 1) : (ℝ × OrthogonalTo v) ≃L[ℝ] V := by
  let L : (ℝ × OrthogonalTo v) →ₗ[ℝ] V :=
    ((LinearMap.id (R := ℝ)).smulRight v).coprod (OrthogonalTo v).subtype
  refine (LinearEquiv.ofBijective L ⟨?_, ?_⟩).toContinuousLinearEquiv
  · apply (injective_iff_map_eq_zero L).mpr
    rintro ⟨t, w⟩ h
    have hq := norm_smul_axis_add_sq v hv t w
    change t • v + (w : V) = 0 at h
    rw [h, norm_zero, zero_pow two_ne_zero] at hq
    have ht : t = 0 := by nlinarith [sq_nonneg ‖w‖]
    have hw : ‖w‖ = 0 := by nlinarith [sq_nonneg t]
    exact Prod.ext ht (norm_eq_zero.mp hw)
  · intro w
    let u : V := w - ⟪v, w⟫_ℝ • v
    have hu : u ∈ OrthogonalTo v := by
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      simp [u, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hv]
    use (⟪v, w⟫_ℝ, ⟨u, hu⟩)
    change ⟪v, w⟫_ℝ • v + u = w
    simp [u]

theorem unitAxisLinearEquiv_apply (v : V) (hv : ‖v‖ = 1) (t : ℝ) (w : OrthogonalTo v) :
    unitAxisLinearEquiv v hv (t, w) = t • v + (w : V) := rfl

theorem unitAxisLinearEquiv_norm_sq (v : V) (hv : ‖v‖ = 1) (t : ℝ) (w : OrthogonalTo v) :
    ‖unitAxisLinearEquiv v hv (t, w)‖ ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
  rw [unitAxisLinearEquiv_apply, norm_smul_axis_add_sq v hv]

/-- Coordinates near the outgoing radial axis, with a
positive longitudinal quadratic term. -/
def positiveMorseAxisLinearEquiv (v : V) (hv : ‖v‖ = 1) :
    (ℝ × (E × OrthogonalTo v)) ≃L[ℝ] (E × V) :=
  (((LinearEquiv.prodAssoc ℝ ℝ E (OrthogonalTo v)).symm.trans
    ((LinearEquiv.prodComm ℝ ℝ E).prodCongr (LinearEquiv.refl ℝ (OrthogonalTo v)))).trans
    ((LinearEquiv.prodAssoc ℝ E ℝ (OrthogonalTo v)).trans
      ((LinearEquiv.refl ℝ E).prodCongr (unitAxisLinearEquiv v hv).toLinearEquiv))).toContinuousLinearEquiv

/-- Coordinates near the incoming radial axis, with a
negative longitudinal quadratic term. -/
def negativeMorseAxisLinearEquiv (e : E) (he : ‖e‖ = 1) :
    (ℝ × (OrthogonalTo e × V)) ≃L[ℝ] (E × V) :=
  (((LinearEquiv.prodAssoc ℝ ℝ (OrthogonalTo e) V).symm).trans
    ((unitAxisLinearEquiv e he).toLinearEquiv.prodCongr (LinearEquiv.refl ℝ V))).toContinuousLinearEquiv

theorem quadraticMorseFunction_positive_axis (v : V) (hv : ‖v‖ = 1)
    (t : ℝ) (w : E × OrthogonalTo v) :
    quadraticMorseFunction (positiveMorseAxisLinearEquiv v hv (t, w)) =
      t ^ 2 + quadraticMorseFunction w := by
  change ‖unitAxisLinearEquiv v hv (t, w.2)‖ ^ 2 - ‖w.1‖ ^ 2 =
    t ^ 2 + (‖w.2‖ ^ 2 - ‖w.1‖ ^ 2)
  rw [unitAxisLinearEquiv_norm_sq]
  ring

theorem quadraticMorseFunction_negative_axis (e : E) (he : ‖e‖ = 1)
    (t : ℝ) (w : OrthogonalTo e × V) :
    quadraticMorseFunction (negativeMorseAxisLinearEquiv e he (t, w)) =
      -t ^ 2 + quadraticMorseFunction w := by
  change ‖w.2‖ ^ 2 - ‖unitAxisLinearEquiv e he (t, w.1)‖ ^ 2 =
    -(t ^ 2) + (‖w.2‖ ^ 2 - ‖w.1‖ ^ 2)
  rw [unitAxisLinearEquiv_norm_sq]
  ring

theorem positiveMorseAxisLinearEquiv_zero_transverse (v : V) (hv : ‖v‖ = 1) (t : ℝ) :
    positiveMorseAxisLinearEquiv v hv (t, (0 : E × OrthogonalTo v)) = (0, t • v) := by
  change (0, unitAxisLinearEquiv v hv (t, (0 : OrthogonalTo v))) = (0, t • v)
  simp [unitAxisLinearEquiv_apply]

theorem negativeMorseAxisLinearEquiv_zero_transverse (e : E) (he : ‖e‖ = 1) (t : ℝ) :
    negativeMorseAxisLinearEquiv e he (t, (0 : OrthogonalTo e × V)) = (t • e, 0) := by
  change (unitAxisLinearEquiv e he (t, (0 : OrthogonalTo e)), 0) = (t • e, 0)
  simp [unitAxisLinearEquiv_apply]

end

end Uniruledness.AbelianCover
