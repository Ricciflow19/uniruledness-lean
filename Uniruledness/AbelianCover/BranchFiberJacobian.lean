import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Jacobians of three branch equations linear in the projective fibre

The branch equations are linear in the three homogeneous fibre coordinates.
The first column has constant coefficients. At a common zero, the derivative
of the fibre determinant is the Jacobian determinant in an affine fibre frame.
-/

namespace Uniruledness.AbelianCover

variable {K : Type*} [CommRing K]

def branchFiberDet (a b c : Fin 3 → K) : K :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
    a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

theorem branchFiberJacobian_first (a b c db dc : Fin 3 → K) (x y : K)
    (h : ∀ i, a i + x * b i + y * c i = 0) :
    branchFiberDet (fun i => x * db i + y * dc i) b c =
      branchFiberDet a db c + branchFiberDet a b dc := by
  have ha : a = fun i => -x * b i - y * c i := by
    funext i
    linear_combination h i
  rw [ha]
  simp only [branchFiberDet]
  ring

theorem branchFiberJacobian_second (a b c db dc : Fin 3 → K) (u y : K)
    (h : ∀ i, u * a i + b i + y * c i = 0) :
    branchFiberDet a (fun i => db i + y * dc i) c =
      branchFiberDet a db c + branchFiberDet a b dc := by
  have hb : b = fun i => -u * a i - y * c i := by
    funext i
    linear_combination h i
  rw [hb]
  simp only [branchFiberDet]
  ring

theorem branchFiberJacobian_third (a b c db dc : Fin 3 → K) (u x : K)
    (h : ∀ i, u * a i + x * b i + c i = 0) :
    branchFiberDet a b (fun i => x * db i + dc i) =
      branchFiberDet a db c + branchFiberDet a b dc := by
  have hc : c = fun i => -u * a i - x * b i := by
    funext i
    linear_combination h i
  rw [hc]
  simp only [branchFiberDet]
  ring

end Uniruledness.AbelianCover
