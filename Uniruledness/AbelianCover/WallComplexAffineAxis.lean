import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Uniruledness.AppendixA.WallCharts

/-!
# Complex affine axes of the toric walls
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- In a maximal affine chart a wall is the coordinate axis for the
third ray. This is its ordinary complex parametrization. -/
def wallComplexAffineAxis (w : WallIndex) (e : Fin 2) : ℂ →L[ℂ] V :=
  ContinuousLinearMap.pi fun j => if j = wallAxis w e then ContinuousLinearMap.id ℂ ℂ else 0

theorem wallComplexAffineAxis_apply (w : WallIndex) (e : Fin 2) (z : ℂ) (j : Fin 3) :
    wallComplexAffineAxis w e z j = if j = wallAxis w e then z else 0 := by
  change (if j = wallAxis w e then ContinuousLinearMap.id ℂ ℂ else 0) z = _
  split_ifs <;> rfl

end

end Uniruledness.AbelianCover
