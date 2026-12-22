import Uniruledness.AbelianCover.ToricRegularCotangentCech

/-!
# The regular cotangent cochains are the kernels of the boundary residues
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

theorem toricRegularCotangentFrame_exact_zero :
    Function.Exact (toricRegularCotangentFrameZero R) (toricLogResidueCechRZero R) := by
  intro v
  change toricLogResidueCechRZero R v = 0 ↔ ∃ x, toricRegularCotangentFrameZero R x = v
  constructor
  · intro h
    have hLift (i : MaximalChart) :=
      (toricLogResidueOnFace_exact R (J := {i}) (by simp) (fun r => v r i)).mp (congrFun h i)
    choose x hx using hLift
    exact ⟨x, funext fun r => funext fun i => congrFun (hx i) r⟩
  · rintro ⟨x, rfl⟩
    funext i
    exact (toricLogResidueOnFace_exact R (J := {i}) (by simp) _).mpr ⟨x i, rfl⟩

theorem toricRegularCotangentFrame_exact_one :
    Function.Exact (toricRegularCotangentFrameOne R) (toricLogResidueCechROne R) := by
  intro v
  change toricLogResidueCechROne R v = 0 ↔ ∃ x, toricRegularCotangentFrameOne R x = v
  constructor
  · intro h
    have hLift (i j : MaximalChart) :=
      (toricLogResidueOnFace_exact R (J := {i, j}) (by simp) (fun r => v r i j)).mp (congrFun (congrFun h i) j)
    choose x hx using hLift
    exact ⟨x, funext fun r => funext fun i => funext fun j => congrFun (hx i j) r⟩
  · rintro ⟨x, rfl⟩
    funext i j
    exact (toricLogResidueOnFace_exact R (J := {i, j}) (by simp) _).mpr ⟨x i j, rfl⟩

variable [IsDomain R]

set_option backward.isDefEq.respectTransparency false in
theorem toricStandardLogCotangent_injective {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) : Function.Injective (toricStandardLogCotangent R s) := by
  letI := chartRing_isDomain R s
  have hNonzero (j : Fin 3) : toricFaceEquations R h j ≠ 0 := by
    change restrictChartRing R h (chartCoordinateMonomial R i j) ≠ 0
    rw [← map_zero (restrictChartRing R h)]
    exact (restrictChartRing_injective R h).ne (AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero)
  intro x y he
  apply (toricFaceCotangentCoordinates R h).injective
  apply diagonalEquationMap_injective (toricFaceEquations R h) hNonzero
  change ((diagonalEquationMap (toricFaceEquations R h)).comp (toricFaceCotangentCoordinates R h).toLinearMap) x =
    ((diagonalEquationMap (toricFaceEquations R h)).comp (toricFaceCotangentCoordinates R h).toLinearMap) y
  rw [← toricFaceLogCotangent_eq_diagonal]
  have h' := congrArg (toricStandardToChartLogEquiv R i s) he
  funext j
  have hj := congrFun h' j
  simpa only [toricStandardToChartLogEquiv_cotangent R h, toricFaceLogCotangent, LinearMap.pi_apply] using hj

private theorem faceSubsetChart {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i := fun _ ha => mem_cechCommonRays.mp ha i hi

theorem toricRegularCotangentFrameZero_injective : Function.Injective (toricRegularCotangentFrameZero R) := by
  intro x y h
  funext i
  apply toricStandardLogCotangent_injective R (faceSubsetChart (i := i) (J := {i}) (by simp))
  funext r
  exact congrFun (congrFun h r) i

theorem toricRegularCotangentFrameOne_injective : Function.Injective (toricRegularCotangentFrameOne R) := by
  intro x y h
  funext i j
  apply toricStandardLogCotangent_injective R (faceSubsetChart (i := i) (J := {i, j}) (by simp))
  funext r
  exact congrFun (congrFun (congrFun h r) i) j

theorem toricRegularCotangentFrameTwo_injective : Function.Injective (toricRegularCotangentFrameTwo R) := by
  intro x y h
  funext i j k
  apply toricStandardLogCotangent_injective R (faceSubsetChart (i := i) (J := {i, j, k}) (by simp))
  funext r
  exact congrFun (congrFun (congrFun (congrFun h r) i) j) k

theorem toricRegularCotangentCechDOne_comp_zero (d : InvariantDivisor) (x : ToricCotangentCechZero R) :
    toricRegularCotangentCechDOne R d (toricRegularCotangentCechDZero R d x) = 0 := by
  apply toricRegularCotangentFrameTwo_injective R
  rw [toricRegularCotangentFrame_comm_one, toricRegularCotangentFrame_comm_zero, map_zero]
  funext r i j k
  exact toricCechDifferentialOne_comp_zero R d (toricRegularCotangentFrameZero R x r) i j k

end Uniruledness.AbelianCover
