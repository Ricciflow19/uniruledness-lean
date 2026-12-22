import Uniruledness.AppendixA.WallLineBundleDegree

/-!
# Pullback degrees along lifted wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] {Z : Scheme.{u}} (p : Z ⟶ toricScheme K)

/-- Pulling the known wall frames through the factorization gives
frames on the lifted wall. -/
def pulledBackDivisor_liftedWallFrames (d : InvariantDivisor) (w : WallIndex)
    (j : wallCurve K w ⟶ Z) (hj : j ≫ p = wallCurveInclusion K w) :
    WallAffineFrames K ((Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback p).obj (cocycleGluedModule K (divisorUnitCocycle K d)))) :=
  fun i => (Scheme.Modules.pullback (wallAffineChart K w i)).mapIso
    (pullbackFactorization j p (wallCurveInclusion K w) hj
      (cocycleGluedModule K (divisorUnitCocycle K d))).symm ≪≫ divisorWallAffineFrame K d w i

/-- Restricting a pulled-back toric divisor module to a lift of a wall
curve gives the same degree as restricting it along the base wall. -/
theorem pulledBackDivisor_liftedWallDegree (d : InvariantDivisor) (w : WallIndex)
    (j : wallCurve K w ⟶ Z) (hj : j ≫ p = wallCurveInclusion K w)
    (E : WallAffineFrames K ((Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback p).obj (cocycleGluedModule K (divisorUnitCocycle K d))))) :
    wallLineBundleDegree K E = (classCoordinates d).dot (wallNumericalClass K w) := by
  let e := pullbackFactorization j p (wallCurveInclusion K w) hj
    (cocycleGluedModule K (divisorUnitCocycle K d))
  exact (wallLineBundleDegree_of_iso K e.symm E (divisorWallAffineFrame K d w)).trans
    (divisorModuleOnWall_degree_pairing K d w (divisorWallAffineFrame K d w))

/-- The degree of the pullback of the ray-zero boundary on any lift of
the distinguished exceptional wall curve is minus two. -/
theorem pulledBackExceptionalBoundary_liftedWallDegree
    (j : wallCurve K 0 ⟶ Z) (hj : j ≫ p = wallCurveInclusion K 0)
    (E : WallAffineFrames K ((Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback p).obj (cocycleGluedModule K (divisorUnitCocycle K (boundaryDivisor 0)))))) :
    wallLineBundleDegree K E = -2 := by
  rw [pulledBackDivisor_liftedWallDegree K p (boundaryDivisor 0) 0 j hj E,
    wallNumericalClass_eq_curveClass]
  decide

/-- The negative of the ray-zero boundary has degree two on every
lift of the exceptional wall curve. -/
theorem pulledBackNegativeExceptionalBoundary_liftedWallDegree
    (j : wallCurve K 0 ⟶ Z) (hj : j ≫ p = wallCurveInclusion K 0)
    (E : WallAffineFrames K ((Scheme.Modules.pullback j).obj
      ((Scheme.Modules.pullback p).obj (cocycleGluedModule K (divisorUnitCocycle K (-boundaryDivisor 0)))))) :
    wallLineBundleDegree K E = 2 := by
  rw [pulledBackDivisor_liftedWallDegree K p (-boundaryDivisor 0) 0 j hj E,
    wallNumericalClass_eq_curveClass]
  decide

end

end Uniruledness.AbelianCover
