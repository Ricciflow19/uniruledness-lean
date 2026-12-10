import Uniruledness.AbelianCover.BranchData
import Uniruledness.AppendixA.WallLineBundleDegree

/-!
# Wall degrees used in the fundamental group and spin calculations
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

variable (K : Type*) [Field K]

/-- All four branch line bundles are the invariant line bundle of the
sixth boundary divisor, so their wall degrees give a diagonal vector. -/
def branchInertiaFromWall (w : WallIndex) : Fin 4 → ZMod 3 :=
  fun _ => (wallLineBundleDegree K (divisorWallAffineFrame K (boundaryDivisor 5) w) : ℤ)

/-- The wall curve of class dual to `H` meets each branch line bundle
in degree one. -/
theorem branchInertiaFromWall_three : branchInertiaFromWall K 3 = 1 := by
  have h : (indexedWallRelation 3).curveClass = ⟨0, 0, 1⟩ := by decide
  have h₅ : classCoordinates (boundaryDivisor 5) = ⟨0, 0, 1⟩ := by decide
  funext i
  simp [branchInertiaFromWall, divisorModuleOnWall_degree_pairing, wallNumericalClass_eq_curveClass,
    h, h₅, Ray.dot]

/-- This wall-degree vector generates the full kernel of the inertia map. -/
theorem branchInertiaFromWall_span_kernel :
    Submodule.span (ZMod 3) ({branchInertiaFromWall K 3} : Set (Fin 4 → ZMod 3)) = inertiaMap.ker := by
  rw [branchInertiaFromWall_three]
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    intro v hv
    rw [Set.mem_singleton_iff] at hv
    subst v
    exact LinearMap.mem_ker.mpr ((inertiaMap_eq_zero_iff 1).mpr (fun _ => rfl))
  · intro v hv
    have h := (inertiaMap_eq_zero_iff v).mp (LinearMap.mem_ker.mp hv)
    have hv' : v = v 3 • (1 : Fin 4 → ZMod 3) := by
      funext i
      simpa [Pi.smul_apply, smul_eq_mul] using h i
    rw [hv']
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

/-- On the wall of class dual to `P`, the toric canonical degree is odd.
Adding twice any four ramification degrees preserves this parity. -/
theorem canonicalWallDegree_with_even_ramification_mod_two (r : Fin 4 → ℤ) :
    ((wallLineBundleDegree K (divisorWallAffineFrame K (fun _ => -1) 0) + 2 * ∑ i, r i : ℤ) :
      ZMod 2) = 1 := by
  have h : (indexedWallRelation 0).curveClass = ⟨1, 0, 0⟩ := by decide
  have hTwo : (2 : ZMod 2) = 0 := by decide
  have hNeg : (-1 : ZMod 2) = 1 := by decide
  norm_num [divisorModuleOnWall_degree_pairing, wallNumericalClass_eq_curveClass, h,
    canonicalDivisorCoordinates, Ray.dot]
  change (-1 : ZMod 2) + 2 * ∑ i, (r i : ZMod 2) = 1
  rw [hTwo, zero_mul, add_zero, hNeg]

end

end Uniruledness.AbelianCover
