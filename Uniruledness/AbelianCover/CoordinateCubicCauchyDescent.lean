import Uniruledness.AbelianCover.NormalizationRayZeroProductCoordinates
import Uniruledness.AbelianCover.CubicCotangentCharacterDescent
import Uniruledness.AbelianCover.ParametricLaurentCoefficient

/-!
# Weighted cubic descent in a selected polydisc coordinate
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set
open scoped ContDiff

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev H := Fin 2 → ℂ

/-- A product of coordinate disks with independent centers and radii. -/
def complexCoordinatePolydisc (c : V) (r : Fin 3 → ℝ) : Set V :=
  {x | ∀ j, x j ∈ ball (c j) (r j)}

theorem complexCoordinatePolydisc_isOpen (c : V) (r : Fin 3 → ℝ) :
    IsOpen (complexCoordinatePolydisc c r) := by
  rw [show complexCoordinatePolydisc c r = ⋂ j : Fin 3, (fun x : V => x j) ⁻¹' ball (c j) (r j) by
    ext x
    simp [complexCoordinatePolydisc]]
  exact isOpen_iInter_of_finite (fun j => isOpen_ball.preimage (continuous_apply j))

private theorem product_symm_coordinate_update (j : Fin 3) (x : V) (z : ℂ) :
    (rayZeroNormalProductEquiv j).symm ((rayZeroNormalProductEquiv j x).1, z) =
      Function.update x j z := by
  let e := rayZeroNormalProductEquiv j
  apply e.injective
  rw [e.apply_symm_apply]
  apply Prod.ext
  · funext k
    change x (j.succAbove k) = Function.update x j z (j.succAbove k)
    rw [Function.update_of_ne (Fin.succAbove_ne _ _)]
  · change z = Function.update x j z j
    rw [Function.update_self]

/-- Apply the weighted Cauchy kernel in one coordinate and leave the
other coordinates as holomorphic parameters. -/
def coordinateCubicCauchyDescent (j a : Fin 3) (f : V → ℂ) (R : ℝ) (x : V) : ℂ :=
  cubicCauchyDescent a (fun z => f (Function.update x j z)) R (x j)

set_option maxHeartbeats 6800000 in
set_option backward.isDefEq.respectTransparency false in
/-- One-coordinate cubic descent is holomorphic on the target
polydisc with the cubed contour radius in the selected coordinate. -/
theorem coordinateCubicCauchyDescent_differentiableOn
    (j a : Fin 3) {c : V} {r : Fin 3 → ℝ} (hc : c j = 0)
    {R : ℝ} (hR : 0 < R) (hRr : R < r j) {f : V → ℂ}
    (hf : DifferentiableOn ℂ f (complexCoordinatePolydisc c r)) :
    DifferentiableOn ℂ (coordinateCubicCauchyDescent j a f R)
      (complexCoordinatePolydisc c (Function.update r j (R ^ 3))) := by
  let e := rayZeroNormalProductEquiv j
  let S : Set H := {p | ∀ k : Fin 2, p k ∈ ball (c (j.succAbove k)) (r (j.succAbove k))}
  have hS : IsOpen S := by
    rw [show S = ⋂ k : Fin 2, (fun p : H => p k) ⁻¹' ball (c (j.succAbove k)) (r (j.succAbove k)) by
      ext p
      simp [S]]
    exact isOpen_iInter_of_finite (fun k => isOpen_ball.preimage (continuous_apply k))
  have hMap : MapsTo e.symm (S ×ˢ closedBall 0 R) (complexCoordinatePolydisc c r) := by
    intro p hp k
    by_cases hk : k = j
    · subst k
      rw [rayZeroNormalProductEquiv_symm_apply_normal, hc]
      exact closedBall_subset_ball hRr hp.2
    · let l := (finSuccAboveEquiv j).symm ⟨k, hk⟩
      have hl : j.succAbove l = k := congrArg Subtype.val ((finSuccAboveEquiv j).apply_symm_apply ⟨k, hk⟩)
      have h := congrArg (fun w : H × ℂ => w.1 l) (e.apply_symm_apply p)
      change e.symm p (j.succAbove l) = p.1 l at h
      rw [← hl, h]
      exact hp.1 l
  have hMap' : MapsTo e (complexCoordinatePolydisc c (Function.update r j (R ^ 3))) (S ×ˢ ball 0 (R ^ 3)) := by
    intro x hx
    constructor
    · intro k
      have hk := hx (j.succAbove k)
      rw [Function.update_of_ne (Fin.succAbove_ne _ _)] at hk
      exact hk
    · have hj := hx j
      rw [Function.update_self, hc] at hj
      exact hj
  have hDiff : DifferentiableOn ℂ (f ∘ e.symm) (S ×ˢ closedBall 0 R) :=
    hf.comp e.symm.differentiable.differentiableOn hMap
  have hL : ContDiff ℝ 1 (fun p : H × ℂ => e.symm p) :=
    (e.symm.toContinuousLinearMap.restrictScalars ℝ).contDiff
  have hSmooth : ContDiffOn ℝ 1 (f ∘ e.symm) (S ×ˢ closedBall 0 R) :=
    ((contDiffOn_real_of_complexDifferentiableOn (complexCoordinatePolydisc_isOpen c r) hf).of_le
      (by simp)).comp hL.contDiffOn hMap
  have h := (cubicCauchyDescent_differentiableOn a hS hR hDiff hSmooth).comp
    e.differentiable.differentiableOn hMap'
  refine h.congr (fun x _ => ?_)
  change coordinateCubicCauchyDescent j a f R x =
    cubicCauchyDescent a (fun z => f (e.symm ((e x).1, z))) R (x j)
  simp only [coordinateCubicCauchyDescent, e, product_symm_coordinate_update]

set_option backward.isDefEq.respectTransparency false in
/-- The descended coefficient reconstructs the original holomorphic
function at each point of the smaller polydisc. -/
theorem coordinateCubicCauchyDescent_factor
    {ξ : ℂ} (hξ : IsPrimitiveRoot ξ 3) (j a : Fin 3) {c x : V} {r : Fin 3 → ℝ} (hc : c j = 0)
    {R : ℝ} (hRr : R < r j) {f : V → ℂ}
    (hf : DifferentiableOn ℂ f (complexCoordinatePolydisc c r))
    (hx : x ∈ complexCoordinatePolydisc c (Function.update r j R))
    (hWeight : ∀ k : Fin 3,
      f (Function.update x j (ξ ^ (k : ℕ) * x j)) = ξ ^ ((k : ℕ) * (a : ℕ)) * f x) :
    x j ^ (a : ℕ) * coordinateCubicCauchyDescent j a f R (Function.update x j (x j ^ 3)) = f x := by
  have hS : DifferentiableOn ℂ (fun z => f (Function.update x j z)) (closedBall 0 R) := by
    apply hf.comp (differentiable_coordinate_update j x).differentiableOn
    intro z hz k
    by_cases hk : k = j
    · subst k
      rw [Function.update_self, hc]
      exact closedBall_subset_ball hRr hz
    · have h := hx k
      rw [Function.update_of_ne hk] at h ⊢
      exact h
  have hj := hx j
  change x j ∈ ball (c j) ((Function.update r j R) j) at hj
  rw [Function.update_self, hc] at hj
  have hW (k : Fin 3) : f (Function.update x j (ξ ^ (k : ℕ) * x j)) =
      ξ ^ ((k : ℕ) * (a : ℕ)) • f (Function.update x j (x j)) := by
    rw [Function.update_eq_self, smul_eq_mul]
    exact hWeight k
  have h := cubicCauchyDescent_factor hξ a hS hj hW
  simpa only [coordinateCubicCauchyDescent, Function.update_self, Function.update_idem,
    Function.update_eq_self, smul_eq_mul] using h

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The one-coordinate contour construction preserves a multiplicative
transformation law in any of the remaining coordinates. -/
theorem coordinateCubicCauchyDescent_other_weight
    (j k a : Fin 3) (hjk : j ≠ k) {c x : V} {r : Fin 3 → ℝ} (hc : c j = 0)
    {R : ℝ} (hR : 0 < R) (hRr : R < r j) {f : V → ℂ} (ρ μ : ℂ)
    (hWeight : ∀ y ∈ complexCoordinatePolydisc c r,
      f (Function.update y k (ρ * y k)) = μ * f y)
    (hx : x ∈ complexCoordinatePolydisc c (Function.update r j (R ^ 3))) :
    coordinateCubicCauchyDescent j a f R (Function.update x k (ρ * x k)) =
      μ * coordinateCubicCauchyDescent j a f R x := by
  let K (z : ℂ) := z ^ (2 - (a : ℕ)) * (z ^ 3 - x j)⁻¹
  have hY (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) :
      Function.update x j z ∈ complexCoordinatePolydisc c r := by
    intro l
    by_cases hl : l = j
    · subst l
      rw [Function.update_self, hc]
      exact closedBall_subset_ball hRr (sphere_subset_closedBall hz)
    · have hlx := hx l
      rw [Function.update_of_ne hl] at hlx ⊢
      exact hlx
  have hEq (z : ℂ) (hz : z ∈ sphere (0 : ℂ) R) :
      K z * f (Function.update (Function.update x k (ρ * x k)) j z) =
        μ * (K z * f (Function.update x j z)) := by
    rw [Function.update_comm hjk.symm]
    have h := hWeight (Function.update x j z) (hY z hz)
    rw [Function.update_of_ne hjk.symm] at h
    rw [h]
    ring
  simp only [coordinateCubicCauchyDescent, cubicCauchyDescent, Function.update_of_ne hjk, smul_eq_mul]
  change (2 * Real.pi * I : ℂ)⁻¹ *
      (∮ z in C(0, R), K z * f (Function.update (Function.update x k (ρ * x k)) j z)) =
    μ * ((2 * Real.pi * I : ℂ)⁻¹ * (∮ z in C(0, R), K z * f (Function.update x j z)))
  rw [circleIntegral.integral_congr hR.le hEq, circleIntegral.integral_const_mul]
  ring

end

end Uniruledness.AbelianCover
