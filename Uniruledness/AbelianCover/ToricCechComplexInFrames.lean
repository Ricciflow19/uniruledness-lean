import Uniruledness.AbelianCover.ToricCechFaceIntersections
import Uniruledness.AppendixA.ToricSections

/-!
# Čech differentials in the local frames of a toric Cartier divisor
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

private theorem cechCommonRays_subset_chart {J : Finset MaximalChart} {i : MaximalChart}
    (hi : i ∈ J) : cechCommonRays J ⊆ chartFacets i :=
  fun a ha => mem_cechCommonRays.mp ha i hi

private theorem cechCommonRays_subset_of_superset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun a ha => mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp ha i (h hi))

noncomputable section

variable (R : Type*) [CommRing R]

/-- Local cochains in degree zero are written in the maximal-chart frames. -/
abbrev ToricCechCochainZero := ∀ i : MaximalChart, ChartRing R (cechCommonRays {i})

/-- Local cochains in degree one use the frame of the first chart. -/
abbrev ToricCechCochainOne := ∀ i j : MaximalChart, ChartRing R (cechCommonRays {i, j})

/-- Local cochains in degree two use the frame of the first chart. -/
abbrev ToricCechCochainTwo := ∀ i j k : MaximalChart, ChartRing R (cechCommonRays {i, j, k})

/-- Local cochains in degree three use the frame of the first chart. -/
abbrev ToricCechCochainThree :=
  ∀ i j k l : MaximalChart, ChartRing R (cechCommonRays {i, j, k, l})

private def cechChangeFrame (d : InvariantDivisor) (J : Finset MaximalChart)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ J) :
    (ChartRing R (cechCommonRays J))ˣ :=
  divisorTransition R d (cechCommonRays_subset_chart hi) (cechCommonRays_subset_chart hj)

private def restrictCechFace {J T : Finset MaximalChart} (h : J ⊆ T) :
    ChartRing R (cechCommonRays J) →ₐ[R] ChartRing R (cechCommonRays T) :=
  restrictChartRing R (cechCommonRays_subset_of_superset h)

def toricCechDifferentialZero (d : InvariantDivisor) (c : ToricCechCochainZero R) :
    ToricCechCochainOne R := fun i j =>
  (cechChangeFrame R d {i, j} i j (by simp) (by simp) : ChartRing R (cechCommonRays {i, j})) *
    restrictCechFace R (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp) (c j) -
    restrictCechFace R (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp) (c i)

def toricCechDifferentialOne (d : InvariantDivisor) (c : ToricCechCochainOne R) :
    ToricCechCochainTwo R := fun i j k =>
  (cechChangeFrame R d {i, j, k} i j (by simp) (by simp) : ChartRing R (cechCommonRays {i, j, k})) *
    restrictCechFace R (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c j k) -
    restrictCechFace R (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c i k) +
    restrictCechFace R (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c i j)

def toricCechDifferentialTwo (d : InvariantDivisor) (c : ToricCechCochainTwo R) :
    ToricCechCochainThree R := fun i j k l =>
  (cechChangeFrame R d {i, j, k, l} i j (by simp) (by simp) :
      ChartRing R (cechCommonRays {i, j, k, l})) *
    restrictCechFace R (show ({j, k, l} : Finset MaximalChart) ⊆ {i, j, k, l} by simp) (c j k l) -
    restrictCechFace R (show ({i, k, l} : Finset MaximalChart) ⊆ {i, j, k, l} by simp) (c i k l) +
    restrictCechFace R (show ({i, j, l} : Finset MaximalChart) ⊆ {i, j, k, l} by simp) (c i j l) -
    restrictCechFace R (show ({i, j, k} : Finset MaximalChart) ⊆ {i, j, k, l} by simp) (c i j k)

/-- In Laurent coordinates, the first frame differential is the usual
alternating restriction differential. -/
theorem toricCechDifferentialZero_toTorus (d : InvariantDivisor) (c : ToricCechCochainZero R)
    (i j : MaximalChart) :
    sectionOnTorus R d i (cechCommonRays {i, j}) (toricCechDifferentialZero R d c i j) =
      sectionOnTorus R d j (cechCommonRays {j}) (c j) -
      sectionOnTorus R d i (cechCommonRays {i}) (c i) := by
  simp only [toricCechDifferentialZero, cechChangeFrame, restrictCechFace, map_sub,
    sectionOnTorus_transition, sectionOnTorus_restrict]

theorem toricCechDifferentialOne_toTorus (d : InvariantDivisor) (c : ToricCechCochainOne R)
    (i j k : MaximalChart) :
    sectionOnTorus R d i (cechCommonRays {i, j, k}) (toricCechDifferentialOne R d c i j k) =
      sectionOnTorus R d j (cechCommonRays {j, k}) (c j k) -
      sectionOnTorus R d i (cechCommonRays {i, k}) (c i k) +
      sectionOnTorus R d i (cechCommonRays {i, j}) (c i j) := by
  simp only [toricCechDifferentialOne, cechChangeFrame, restrictCechFace, map_sub, map_add,
    sectionOnTorus_transition, sectionOnTorus_restrict]

theorem toricCechDifferentialTwo_toTorus (d : InvariantDivisor) (c : ToricCechCochainTwo R)
    (i j k l : MaximalChart) :
    sectionOnTorus R d i (cechCommonRays {i, j, k, l}) (toricCechDifferentialTwo R d c i j k l) =
      sectionOnTorus R d j (cechCommonRays {j, k, l}) (c j k l) -
      sectionOnTorus R d i (cechCommonRays {i, k, l}) (c i k l) +
      sectionOnTorus R d i (cechCommonRays {i, j, l}) (c i j l) -
      sectionOnTorus R d i (cechCommonRays {i, j, k}) (c i j k) := by
  simp only [toricCechDifferentialTwo, cechChangeFrame, restrictCechFace, map_sub, map_add,
    sectionOnTorus_transition, sectionOnTorus_restrict]

end

end Uniruledness.AbelianCover
