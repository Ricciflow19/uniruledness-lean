import Uniruledness.AbelianCover.ToricBoundaryCechComplex
import Uniruledness.AbelianCover.ToricStandardLogResidueExactness

/-!
# The logarithmic residue map on toric Čech cochains
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (R : Type*) [CommRing R]

private theorem commonRays_monotone {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun a ha => mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp ha i (h hi))

/-- Use the fixed torus logarithmic frame on every common face. -/
abbrev toricLogResidueOnFace (J : Finset MaximalChart) :
    (Fin 3 → ChartRing R (cechCommonRays J)) →ₗ[R] ToricBoundaryCechSection R J :=
  toricStandardLogResidueFamily R (cechCommonRays J)

theorem toricLogResidueOnFace_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (v : Fin 3 → ChartRing R (cechCommonRays J)) :
    toricLogResidueOnFace R T (fun r => restrictCechFace R h (v r)) =
      toricBoundaryCechRes R h (toricLogResidueOnFace R J v) := by
  funext a
  exact toricStandardLogResidue_restrict R (commonRays_monotone h) a.property v

theorem toricLogResidueOnFace_mul (J : Finset MaximalChart)
    (c : ChartRing R (cechCommonRays J)) (v : Fin 3 → ChartRing R (cechCommonRays J)) :
    toricLogResidueOnFace R J (fun r => c * v r) =
      fun a => boundaryResidueMap R a.property c * toricLogResidueOnFace R J v a := by
  funext a
  let rayMap := toricStandardRayFunctional R (cechCommonRays J) a.val
  change boundaryResidueMap R a.property (rayMap (c • v)) =
    boundaryResidueMap R a.property c * boundaryResidueMap R a.property (rayMap v)
  rw [map_smul, smul_eq_mul, map_mul]

theorem toricLogResidueOnFace_exact {J : Finset MaximalChart} (hJ : J.Nonempty) :
    Function.Exact ((toricStandardLogCotangent R (cechCommonRays J)).restrictScalars R)
      (toricLogResidueOnFace R J) := by
  obtain ⟨i, hi⟩ := hJ
  exact toricStandardLogResidueFamily_exact R (fun a ha => mem_cechCommonRays.mp ha i hi)

theorem toricLogResidueOnFace_surjective {J : Finset MaximalChart} (hJ : J.Nonempty) :
    Function.Surjective (toricLogResidueOnFace R J) := by
  obtain ⟨i, hi⟩ := hJ
  exact toricStandardLogResidueFamily_surjective R (fun a ha => mem_cechCommonRays.mp ha i hi)

def toricLogResidueCechZero (v : Fin 3 → ToricCechCochainZero R) : ToricBoundaryCechZero R :=
  fun i => toricLogResidueOnFace R {i} (fun r => v r i)

def toricLogResidueCechOne (v : Fin 3 → ToricCechCochainOne R) : ToricBoundaryCechOne R :=
  fun i j => toricLogResidueOnFace R {i, j} (fun r => v r i j)

def toricLogResidueCechTwo (v : Fin 3 → ToricCechCochainTwo R) : ToricBoundaryCechTwo R :=
  fun i j k => toricLogResidueOnFace R {i, j, k} (fun r => v r i j k)

set_option backward.isDefEq.respectTransparency false in
/-- Residues commute with the alternating differential in degree zero. -/
theorem toricLogResidueCech_comm_zero (d : InvariantDivisor) (v : Fin 3 → ToricCechCochainZero R) :
    toricLogResidueCechOne R (fun r => toricCechDifferentialZero R d (v r)) =
      toricBoundaryCechDifferentialZero R d (toricLogResidueCechZero R v) := by
  funext i j
  let J : Finset MaximalChart := {i, j}
  let t := (cechChangeFrame R d J i j (by simp [J]) (by simp [J]) : ChartRing R (cechCommonRays J))
  let hi : ({i} : Finset MaximalChart) ⊆ J := by simp [J]
  let hj : ({j} : Finset MaximalChart) ⊆ J := by simp [J]
  change toricLogResidueOnFace R J ((fun r => t * restrictCechFace R hj (v r j)) -
    (fun r => restrictCechFace R hi (v r i))) = _
  rw [map_sub, toricLogResidueOnFace_mul, toricLogResidueOnFace_restrict, toricLogResidueOnFace_restrict]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Residues commute with the alternating differential in degree one. -/
theorem toricLogResidueCech_comm_one (d : InvariantDivisor) (v : Fin 3 → ToricCechCochainOne R) :
    toricLogResidueCechTwo R (fun r => toricCechDifferentialOne R d (v r)) =
      toricBoundaryCechDifferentialOne R d (toricLogResidueCechOne R v) := by
  funext i j k
  let J : Finset MaximalChart := {i, j, k}
  let t := (cechChangeFrame R d J i j (by simp [J]) (by simp [J]) : ChartRing R (cechCommonRays J))
  let hjk : ({j, k} : Finset MaximalChart) ⊆ J := by simp [J]
  let hik : ({i, k} : Finset MaximalChart) ⊆ J := by simp [J]
  let hij : ({i, j} : Finset MaximalChart) ⊆ J := by simp [J]
  change toricLogResidueOnFace R J ((fun r => t * restrictCechFace R hjk (v r j k)) -
    (fun r => restrictCechFace R hik (v r i k)) + (fun r => restrictCechFace R hij (v r i j))) = _
  rw [map_add, map_sub, toricLogResidueOnFace_mul, toricLogResidueOnFace_restrict,
    toricLogResidueOnFace_restrict, toricLogResidueOnFace_restrict]
  rfl

end

end Uniruledness.AbelianCover
