import Uniruledness.AbelianCover.ToricCechSectionCoordinates
import Uniruledness.AbelianCover.ToricCechExactnessInFrames

/-!
# The Čech differential on the actual affine section modules
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (R : Type u) [CommRing R]

abbrev ToricModuleCechZero (M : (toricScheme R).Modules) :=
  ∀ i : MaximalChart, Γ(M, ({i} : Finset MaximalChart).inf (toricCechChartOpen R))

abbrev ToricModuleCechOne (M : (toricScheme R).Modules) :=
  ∀ i j : MaximalChart, Γ(M, ({i, j} : Finset MaximalChart).inf (toricCechChartOpen R))

abbrev ToricModuleCechTwo (M : (toricScheme R).Modules) :=
  ∀ i j k : MaximalChart, Γ(M, ({i, j, k} : Finset MaximalChart).inf (toricCechChartOpen R))

def toricModuleCechDifferentialZero {M : (toricScheme R).Modules} (a : ToricModuleCechZero R M) :
    ToricModuleCechOne R M := fun i j =>
  moduleRes M (cechOpen_le R (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp)) (a j) -
    moduleRes M (cechOpen_le R (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp)) (a i)

def toricModuleCechDifferentialOne {M : (toricScheme R).Modules} (b : ToricModuleCechOne R M) :
    ToricModuleCechTwo R M := fun i j k =>
  moduleRes M (cechOpen_le R (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)) (b j k) -
    moduleRes M (cechOpen_le R (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)) (b i k) +
    moduleRes M (cechOpen_le R (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp)) (b i j)

def toricModuleCechZeroCoordinate {M : (toricScheme R).Modules}
    (F : MaximalChartFrames R M) (a : ToricModuleCechZero R M) : ToricCechCochainZero R := fun i =>
  toricCechSectionCoordinate R F {i} (by simp) i (by simp) (a i)

def toricModuleCechOneCoordinate {M : (toricScheme R).Modules}
    (F : MaximalChartFrames R M) (b : ToricModuleCechOne R M) : ToricCechCochainOne R := fun i j =>
  toricCechSectionCoordinate R F {i, j} (by simp) i (by simp) (b i j)

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first differential on geometric sections is the ring-valued
differential when every intersection is expressed in its first frame. -/
theorem toricModuleCechDifferentialZero_coordinate (d : InvariantDivisor)
    (a : ToricModuleCechZero R (cocycleGluedModule R (divisorUnitCocycle R d))) (i j : MaximalChart) :
    let F := cocycleGluedModuleChartFrames R (divisorUnitCocycle R d)
    toricModuleCechOneCoordinate R F (toricModuleCechDifferentialZero R a) i j =
      toricCechDifferentialZero R d (toricModuleCechZeroCoordinate R F a) i j := by
  let F := cocycleGluedModuleChartFrames R (divisorUnitCocycle R d)
  simp only [toricModuleCechDifferentialZero, toricModuleCechOneCoordinate, map_sub]
  rw [toricCechSectionCoordinate_cartierTransition R d {i, j} (by simp) i j (by simp) (by simp),
    toricCechSectionCoordinate_restrict R F {j} {i, j} (by simp) (by simp)
      (by simp : ({j} : Finset MaximalChart) ⊆ {i, j}) j (by simp),
    toricCechSectionCoordinate_restrict R F {i} {i, j} (by simp) (by simp)
      (by simp : ({i} : Finset MaximalChart) ⊆ {i, j}) i (by simp)] <;> rfl

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricModuleCechDifferentialOne_coordinate (d : InvariantDivisor)
    (b : ToricModuleCechOne R (cocycleGluedModule R (divisorUnitCocycle R d))) (i j k : MaximalChart) :
    let F := cocycleGluedModuleChartFrames R (divisorUnitCocycle R d)
    toricCechSectionCoordinate R F {i, j, k} (by simp) i (by simp)
        (toricModuleCechDifferentialOne R b i j k) =
      toricCechDifferentialOne R d (toricModuleCechOneCoordinate R F b) i j k := by
  let F := cocycleGluedModuleChartFrames R (divisorUnitCocycle R d)
  simp only [toricModuleCechDifferentialOne, map_sub, map_add]
  rw [toricCechSectionCoordinate_cartierTransition R d {i, j, k} (by simp) i j (by simp) (by simp),
    toricCechSectionCoordinate_restrict R F {j, k} {i, j, k} (by simp) (by simp)
      (by simp : ({j, k} : Finset MaximalChart) ⊆ {i, j, k}) j (by simp),
    toricCechSectionCoordinate_restrict R F {i, k} {i, j, k} (by simp) (by simp)
      (by simp : ({i, k} : Finset MaximalChart) ⊆ {i, j, k}) i (by simp),
    toricCechSectionCoordinate_restrict R F {i, j} {i, j, k} (by simp) (by simp)
      (by simp : ({i, j} : Finset MaximalChart) ⊆ {i, j, k}) i (by simp)] <;> rfl

end

end Uniruledness.AbelianCover
