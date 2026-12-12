import Uniruledness.AbelianCover.CoordinateOneFormWedge
import Uniruledness.AbelianCover.CoordinateTwoFormPoincare

/-!
# Wedge powers of locally exact two-forms
-/

namespace Uniruledness.AbelianCover

open Filter ContinuousAlternatingMap
open scoped ContDiff Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev Form (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) :=
  V [⋀^Fin n]→L[ℝ] ℝ

/-- Wedge powers of a coordinate two-form. The zeroth power is the
constant zero-degree form with coefficient one. -/
def coordinateTwoFormPower (η : Form E 2) : (k : ℕ) → Form E (2 * k)
  | 0 => constOfIsEmpty ℝ E (Fin 0) 1
  | k + 1 => coordinateWedgeTwo η (coordinateTwoFormPower η k)

/-- The coordinate wedge powers are compatible with changes of frame. -/
theorem coordinateTwoFormPower_pullback (A : E →L[ℝ] F) (η : Form F 2) (k : ℕ) :
    coordinateTwoFormPower (η.compContinuousLinearMap A) k =
      (coordinateTwoFormPower η k).compContinuousLinearMap A := by
  induction k with
  | zero => ext v; rfl
  | succ k ih =>
    rw [coordinateTwoFormPower, coordinateTwoFormPower, ih, coordinateWedgeTwo_pullback]

private theorem contDiffOn_extDeriv_smooth {n : ℕ} {U : Set E} {η : E → Form E n}
    (hU : IsOpen U) (hη : ContDiffOn ℝ ∞ η U) : ContDiffOn ℝ ∞ (extDeriv η) U := by
  let A : (E →L[ℝ] Form E n) →L[ℝ] Form E (n + 1) := alternatizeUncurryFinCLM ℝ E ℝ
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ η) U := hη.fderiv_of_isOpen hU (by simp)
  change ContDiffOn ℝ ∞ (A ∘ fderiv ℝ η) U
  exact A.contDiff.comp_contDiffOn hD

/-- Wedge powers of a locally exact two-form are smooth and closed.
Local one-form primitives suffice, since exterior differentiation
is determined on each neighborhood. -/
theorem coordinateTwoFormPower_smooth_closed {U : Set E} (hU : IsOpen U) (η : E → Form E 2)
    (hLocal : ∀ x ∈ U, ∃ θ : E → E →L[ℝ] ℝ, ContDiff ℝ ∞ θ ∧
      η =ᶠ[𝓝 x] extDeriv (fun y => ofSubsingleton ℝ E ℝ 0 (θ y))) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x => coordinateTwoFormPower (η x) k) U ∧
      ∀ x ∈ U, extDeriv (fun y => coordinateTwoFormPower (η y) k) x = 0 := by
  induction k with
  | zero =>
    refine ⟨contDiffOn_const, fun x _ => ?_⟩
    change extDeriv (fun _ : E => constOfIsEmpty ℝ E (Fin 0) (1 : ℝ)) x = 0
    rw [extDeriv, fderiv_fun_const, ← alternatizeUncurryFinCLM_apply]
    exact map_zero (alternatizeUncurryFinCLM ℝ E ℝ)
  | succ k ih =>
    let B (y : E) := coordinateTwoFormPower (η y) k
    have hStep (x : E) (hx : x ∈ U) : ∃ γ : E → Form E (2 * k + 1),
        ContDiffOn ℝ ∞ γ U ∧
        (fun y => coordinateTwoFormPower (η y) (k + 1)) =ᶠ[𝓝 x] extDeriv γ := by
      obtain ⟨θ, hθ, hEq⟩ := hLocal x hx
      let γ := fun y => coordinateWedgeOne (θ y) (B y)
      refine ⟨γ, coordinateWedgeOne_contDiffOn hθ.contDiffOn ih.1, ?_⟩
      filter_upwards [hEq, hU.eventually_mem hx] with y hy hyU
      change coordinateWedgeTwo (η y) (B y) = extDeriv γ y
      rw [hy]
      exact (extDeriv_coordinateWedgeOne_of_closed θ B y (hθ.differentiable (by simp) y)
        (ih.1.differentiableOn (by simp) y hyU |>.differentiableAt (hU.mem_nhds hyU))
        (ih.2 y hyU)).symm
    constructor
    · refine hU.contDiffOn_iff.mpr fun x hx => ?_
      obtain ⟨γ, hγ, hNear⟩ := hStep x hx
      exact ((contDiffOn_extDeriv_smooth hU hγ).contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq hNear
    · intro x hx
      obtain ⟨γ, hγ, hNear⟩ := hStep x hx
      rw [hNear.extDeriv_eq]
      exact extDeriv_extDeriv_apply (hγ.contDiffAt (hU.mem_nhds hx)) (by simp)

/-- Smooth closed two-forms have smooth closed wedge powers on open sets. -/
theorem coordinateTwoFormPower_smooth_closed_of_closed [HasContDiffBump E]
    {U : Set E} (hU : IsOpen U) (η : E → Form E 2) (hη : ContDiffOn ℝ ∞ η U)
    (hClosed : ∀ x ∈ U, extDeriv η x = 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun x => coordinateTwoFormPower (η x) k) U ∧
      ∀ x ∈ U, extDeriv (fun y => coordinateTwoFormPower (η y) k) x = 0 :=
  coordinateTwoFormPower_smooth_closed hU η
    (exists_smooth_localPrimitive_of_closedTwoForm hU η hη hClosed) k

end

end Uniruledness.AbelianCover
