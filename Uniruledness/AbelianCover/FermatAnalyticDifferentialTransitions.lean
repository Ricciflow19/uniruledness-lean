import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Analytic compatibility of the flat differential between Fermat charts
-/

namespace Uniruledness.AbelianCover

open Filter
open scoped Topology

noncomputable section

set_option maxHeartbeats 4800000 in
private theorem fermat_tangent_equation {x y : ℂ → ℂ} {a dx dy : ℂ}
    (hx : HasDerivAt x dx a) (hy : HasDerivAt y dy a)
    (hCurve : ∀ᶠ z in 𝓝 a, x z ^ 3 + y z ^ 3 = -1) :
    x a ^ 2 * dx + y a ^ 2 * dy = 0 := by
  have hZero := (hasDerivAt_const a (-1 : ℂ)).congr_of_eventuallyEq hCurve
  have hSum : HasDerivAt (fun z => x z ^ 3 + y z ^ 3)
      ((3 : ℕ) * x a ^ (3 - 1) * dx + (3 : ℕ) * y a ^ (3 - 1) * dy) a :=
    HasDerivAt.add (hx.pow 3) (hy.pow 3)
  have h := hSum.deriv.symm.trans hZero.deriv
  norm_num at h
  linear_combination h / 3

set_option maxHeartbeats 5200000 in
/-- On the overlap where the first affine coordinate is nonzero, the
analytic one-form (y\,dx-x\,dy) is preserved by the cyclic change
((x,y)\mapsto(y/x,1/x)). -/
theorem fermatAnalyticDifferential_change_first {x y : ℂ → ℂ} {a dx dy : ℂ}
    (hx : HasDerivAt x dx a) (hy : HasDerivAt y dy a)
    (hCurve : ∀ᶠ z in 𝓝 a, x z ^ 3 + y z ^ 3 = -1) (h₀ : x a ≠ 0) :
    (x a)⁻¹ * deriv (fun z => y z / x z) a -
      (y a / x a) * deriv (fun z => (x z)⁻¹) a =
        y a * dx - x a * dy := by
  have hTan := fermat_tangent_equation hx hy hCurve
  have hAt := hCurve.self_of_nhds
  have hScalar : x a ^ 2 * (y a * dx - x a * dy) = dy := by
    linear_combination y a * hTan - dy * hAt
  have hDiv := (hy.div hx h₀).deriv
  have hInv := (hx.inv h₀).deriv
  change deriv (fun z => y z / x z) a = _ at hDiv
  change deriv (fun z => (x z)⁻¹) a = _ at hInv
  rw [hDiv, hInv]
  calc
    _ = dy / x a ^ 2 := by field_simp [h₀] <;> ring
    _ = _ := (div_eq_iff (pow_ne_zero 2 h₀)).mpr (by rw [mul_comm]; exact hScalar.symm)

/-- On the other overlap the same analytic one-form is preserved by
the cyclic change ((x,y)\mapsto(1/y,x/y)). -/
theorem fermatAnalyticDifferential_change_second {x y : ℂ → ℂ} {a dx dy : ℂ}
    (hx : HasDerivAt x dx a) (hy : HasDerivAt y dy a)
    (hCurve : ∀ᶠ z in 𝓝 a, x z ^ 3 + y z ^ 3 = -1) (h₀ : y a ≠ 0) :
    (x a / y a) * deriv (fun z => (y z)⁻¹) a -
      (y a)⁻¹ * deriv (fun z => x z / y z) a =
        y a * dx - x a * dy := by
  have hSwap : ∀ᶠ z in 𝓝 a, y z ^ 3 + x z ^ 3 = -1 :=
    hCurve.mono (fun z hz => (add_comm _ _).trans hz)
  have h := fermatAnalyticDifferential_change_first hy hx hSwap h₀
  linear_combination -h

end

end Uniruledness.AbelianCover
