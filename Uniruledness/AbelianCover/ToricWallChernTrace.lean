import Uniruledness.AbelianCover.ToricCartierChernClassCoordinates
import Uniruledness.AbelianCover.ToricWallCechAlgebraMaps
import Uniruledness.AbelianCover.WallCotangentChernDegree

/-!
# Wall evaluation of toric cotangent Chern classes
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private abbrev untwistedFrame : InvariantDivisor := liftCoordinates ⟨0, 0, -(0 : ℤ)⟩

private def toricWallCotangentTraceOnCochains (w : WallIndex) :
    ToricCotangentCechOne K →ₗ[K] K where
  toFun c := wallLaurentCotangentTrace K
    (cotangentOfAlgHom (toricWallLaurentCechEvaluation K w) (c (wallChart w 0) (wallChart w 1)))
  map_add' x y := by simp only [Pi.add_apply, map_add]
  map_smul' a x := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply]

/-- A differential regular on either affine wall chart contributes zero trace. -/
theorem wallLaurentAffineEvaluation_trace_zero (e : Fin 2) (x : Ω[Polynomial K⁄K]) :
    wallLaurentCotangentTrace K (cotangentOfAlgHom (wallLaurentAffineEvaluation K e) x) = 0 := by
  apply LinearMap.mem_ker.mp
  rw [wallLaurentCotangentTrace_ker]
  fin_cases e
  · exact (le_sup_left : (cotangentOfAlgHom (Polynomial.toLaurentAlg (R := K))).range ≤
      wallLaurentCotangentBoundaries K) ⟨x, rfl⟩
  · exact (le_sup_right :
      (cotangentOfAlgHom (LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg)).range ≤
        wallLaurentCotangentBoundaries K) ⟨x, rfl⟩

private theorem toricWallRestriction_trace_zero (w : WallIndex) (e : Fin 2)
    (x : ToricCotangentCechSection K {wallChart w e}) :
    wallLaurentCotangentTrace K (cotangentOfAlgHom (toricWallLaurentCechEvaluation K w)
      (toricRegularCotangentRes K (Finset.singleton_subset_iff.mpr (wallCechChart_mem_pair w e)) x)) = 0 := by
  let r := restrictCechFace K (Finset.singleton_subset_iff.mpr (wallCechChart_mem_pair w e))
  let p := toricWallLaurentCechEvaluation K w
  let q := toricWallAffineCechEvaluation K w e
  let a := wallLaurentAffineEvaluation K e
  have h : (cotangentOfAlgHom p).comp (cotangentOfAlgHom r) =
      (cotangentOfAlgHom a).comp (cotangentOfAlgHom q) := by
    rw [← cotangentOfAlgHom_comp, toricWallAffineCechEvaluation_restrict, cotangentOfAlgHom_comp]
  change wallLaurentCotangentTrace K (((cotangentOfAlgHom p).comp (cotangentOfAlgHom r)) x) = 0
  rw [h]
  exact wallLaurentAffineEvaluation_trace_zero K e (cotangentOfAlgHom q x)

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem toricWallCotangentTrace_coboundary (w : WallIndex) (c : ToricCotangentCechZero K) :
    toricWallCotangentTraceOnCochains K w (toricRegularCotangentCechDZero K untwistedFrame c) = 0 := by
  let i := wallChart w 0
  let j := wallChart w 1
  let J : Finset MaximalChart := {i, j}
  have hPrincipal : untwistedFrame = principalCharacterCoefficients (0 : Character) := by
    funext a
    fin_cases a <;> decide
  have hU : cechChangeFrame K untwistedFrame J i j (by simp [J]) (by simp [J]) = 1 := by
    rw [hPrincipal, cechChangeFrame, divisorTransition_principal]
  change wallLaurentCotangentTrace K (cotangentOfAlgHom (toricWallLaurentCechEvaluation K w)
    ((cechChangeFrame K untwistedFrame J i j (by simp [J]) (by simp [J]) :
        ChartRing K (cechCommonRays J)) •
      toricRegularCotangentRes K (show ({j} : Finset MaximalChart) ⊆ J by simp [J]) (c j) -
      toricRegularCotangentRes K (show ({i} : Finset MaximalChart) ⊆ J by simp [J]) (c i))) = 0
  rw [hU, Units.val_one, one_smul, map_sub, map_sub]
  exact sub_eq_zero.mpr ((toricWallRestriction_trace_zero K w 1 (c j)).trans
    (toricWallRestriction_trace_zero K w 0 (c i)).symm)

/-- Evaluation on a wall descends through coboundaries to the toric
regular cotangent Čech cohomology. -/
def toricWallCotangentCechTrace (w : WallIndex) : ToricRegularCotangentCechHOne K untwistedFrame →ₗ[K] K :=
  (toricRegularCotangentCechBoundary K untwistedFrame).range.liftQ
    ((toricWallCotangentTraceOnCochains K w).domRestrict
      (toricRegularCotangentCechDOne K untwistedFrame).ker) (by
        rintro _ ⟨x, rfl⟩
        exact LinearMap.mem_ker.mpr (toricWallCotangentTrace_coboundary K w x))

/-- Evaluation of the toric Cartier class along the wall realizes
the degree pairing on divisor coordinates. -/
theorem toricCartierChernClass_wall_trace (d : InvariantDivisor) (w : WallIndex) :
    toricWallCotangentCechTrace K w (toricCartierChernClassInTrivialFrame K d) =
      ((classCoordinates d).dot (wallNumericalClass K w) : K) := by
  change wallLaurentCotangentTrace K (cotangentOfAlgHom (toricWallLaurentCechEvaluation K w)
    (unitDLog K (cechChangeFrame K d {wallChart w 0, wallChart w 1}
      (wallChart w 0) (wallChart w 1) (by simp) (by simp)))) = _
  rw [cotangentOfAlgHom_unitDLog, toricWallLaurentCechEvaluation_transition, wallLaurentCotangentTrace_dlog,
    wallDivisorTransition_eq_T, orderAtChartOrigin_T, ← wallCombinationDegree_eq_pairing]
  simp only [wallCombinationDegree, wallBoundaryDegree_eq_coefficient]

end

end Uniruledness.AbelianCover
