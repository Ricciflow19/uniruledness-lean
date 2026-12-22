import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.ToricBoundarySectionsGluing
import Uniruledness.AbelianCover.ToricCechComplexInFrames

/-!
# Čech cochains of the twisted toric boundary residue rings
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (R : Type*) [CommRing R]

private theorem boundaryCechRays_subset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun a ha => mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp ha i (h hi))

abbrev ToricBoundaryCechSection (J : Finset MaximalChart) :=
  ∀ a : cechCommonRays J, BoundaryFaceRing R (cechCommonRays J) a.val

abbrev ToricBoundaryCechZero := ∀ i : MaximalChart, ToricBoundaryCechSection R {i}
abbrev ToricBoundaryCechOne := ∀ i j : MaximalChart, ToricBoundaryCechSection R {i, j}
abbrev ToricBoundaryCechTwo := ∀ i j k : MaximalChart, ToricBoundaryCechSection R {i, j, k}

def toricBoundaryCechRes {J T : Finset MaximalChart} (h : J ⊆ T)
    (x : ToricBoundaryCechSection R J) : ToricBoundaryCechSection R T :=
  fun a => restrictBoundaryFaceRing R (boundaryCechRays_subset h) a.val
    (x ⟨a.val, boundaryCechRays_subset h a.property⟩)

def toricBoundaryCechChangeFrame (d : InvariantDivisor) (J : Finset MaximalChart)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ J)
    (x : ToricBoundaryCechSection R J) : ToricBoundaryCechSection R J :=
  fun a => boundaryResidueMap R a.property (cechChangeFrame R d J i j hi hj) * x a

def toricBoundaryCechDifferentialZero (d : InvariantDivisor) (c : ToricBoundaryCechZero R) :
    ToricBoundaryCechOne R := fun i j =>
  toricBoundaryCechChangeFrame R d {i, j} i j (by simp) (by simp)
      (toricBoundaryCechRes R (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp) (c j)) -
    toricBoundaryCechRes R (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp) (c i)

def toricBoundaryCechDifferentialOne (d : InvariantDivisor) (c : ToricBoundaryCechOne R) :
    ToricBoundaryCechTwo R := fun i j k =>
  toricBoundaryCechChangeFrame R d {i, j, k} i j (by simp) (by simp)
      (toricBoundaryCechRes R (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c j k)) -
    toricBoundaryCechRes R (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c i k) +
    toricBoundaryCechRes R (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c i j)

set_option backward.isDefEq.respectTransparency false in
theorem toricBoundaryCechDifferentialZero_toTorus (d : InvariantDivisor)
    (c : ToricBoundaryCechZero R) (i j : MaximalChart) (a : cechCommonRays ({i, j} : Finset MaximalChart)) :
    boundarySectionOnTorus R d i _ a.val (toricBoundaryCechDifferentialZero R d c i j a) =
      boundarySectionOnTorus R d j _ a.val
        (c j ⟨a.val, boundaryCechRays_subset (by simp : ({j} : Finset MaximalChart) ⊆ {i, j}) a.property⟩) -
      boundarySectionOnTorus R d i _ a.val
        (c i ⟨a.val, boundaryCechRays_subset (by simp : ({i} : Finset MaximalChart) ⊆ {i, j}) a.property⟩) := by
  simp only [toricBoundaryCechDifferentialZero, Pi.sub_apply, map_sub, toricBoundaryCechChangeFrame,
    cechChangeFrame, boundarySectionOnTorus_transition, toricBoundaryCechRes, boundarySectionOnTorus_restrict]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricBoundaryCechDifferentialOne_toTorus (d : InvariantDivisor)
    (c : ToricBoundaryCechOne R) (i j k : MaximalChart)
    (a : cechCommonRays ({i, j, k} : Finset MaximalChart)) :
    boundarySectionOnTorus R d i _ a.val (toricBoundaryCechDifferentialOne R d c i j k a) =
      boundarySectionOnTorus R d j _ a.val
        (c j k ⟨a.val, boundaryCechRays_subset (by simp : ({j, k} : Finset MaximalChart) ⊆ {i, j, k}) a.property⟩) -
      boundarySectionOnTorus R d i _ a.val
        (c i k ⟨a.val, boundaryCechRays_subset (by simp : ({i, k} : Finset MaximalChart) ⊆ {i, j, k}) a.property⟩) +
      boundarySectionOnTorus R d i _ a.val
        (c i j ⟨a.val, boundaryCechRays_subset (by simp : ({i, j} : Finset MaximalChart) ⊆ {i, j, k}) a.property⟩) := by
  simp only [toricBoundaryCechDifferentialOne, Pi.add_apply, Pi.sub_apply, map_add, map_sub,
    toricBoundaryCechChangeFrame, cechChangeFrame, boundarySectionOnTorus_transition,
    toricBoundaryCechRes, boundarySectionOnTorus_restrict]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Boundary residue cochains with the Cartier transitions form a
complex, checked in the common Laurent frame. -/
theorem toricBoundaryCechDifferentialOne_comp_zero (d : InvariantDivisor)
    (c : ToricBoundaryCechZero R) :
    toricBoundaryCechDifferentialOne R d (toricBoundaryCechDifferentialZero R d c) = 0 := by
  funext i j k a
  apply boundarySectionOnTorus_injective R d i _ a.val
  let b (J : Finset MaximalChart) (hJ : J ⊆ {i, j, k}) : cechCommonRays J :=
    ⟨a.val, boundaryCechRays_subset hJ a.property⟩
  rw [toricBoundaryCechDifferentialOne_toTorus R d _ i j k a,
    toricBoundaryCechDifferentialZero_toTorus R d c j k (b {j, k} (by simp)),
    toricBoundaryCechDifferentialZero_toTorus R d c i k (b {i, k} (by simp)),
    toricBoundaryCechDifferentialZero_toTorus R d c i j (b {i, j} (by simp))]
  simp only [Pi.zero_apply, map_zero]
  abel

end

end Uniruledness.AbelianCover
