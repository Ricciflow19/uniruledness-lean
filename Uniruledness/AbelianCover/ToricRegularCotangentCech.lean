import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.CotangentAlgebraMaps
import Uniruledness.AbelianCover.ToricLogResidueCechLinear
import Uniruledness.AppendixA.ChartUnits

/-!
# Regular Kähler differentials on the toric Čech intersections
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (R : Type*) [CommRing R]

abbrev ToricCotangentCechSection (J : Finset MaximalChart) := Ω[ChartRing R (cechCommonRays J)⁄R]

abbrev ToricCotangentCechZero := ∀ i : MaximalChart, ToricCotangentCechSection R {i}
abbrev ToricCotangentCechOne := ∀ i j : MaximalChart, ToricCotangentCechSection R {i, j}
abbrev ToricCotangentCechTwo := ∀ i j k : MaximalChart, ToricCotangentCechSection R {i, j, k}

def toricRegularCotangentRes {J T : Finset MaximalChart} (h : J ⊆ T) :
    ToricCotangentCechSection R J →ₗ[R] ToricCotangentCechSection R T :=
  cotangentOfAlgHom (restrictCechFace R h)

private theorem cotangentCommonRays_subset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J :=
  fun a ha => mem_cechCommonRays.mpr fun i hi => mem_cechCommonRays.mp ha i (h hi)

theorem toricStandardLogCotangent_restrict {J T : Finset MaximalChart} (h : J ⊆ T)
    (x : ToricCotangentCechSection R J) :
    toricStandardLogCotangent R (cechCommonRays T) (toricRegularCotangentRes R h x) =
      (fun r => restrictCechFace R h (toricStandardLogCotangent R (cechCommonRays J) x r)) := by
  funext r
  fin_cases r
  · exact toricRayCotangent_map R (cotangentCommonRays_subset h) 0 x
  · exact toricRayCotangent_map R (cotangentCommonRays_subset h) 2 x
  · exact toricRayCotangent_map R (cotangentCommonRays_subset h) 3 x

def toricRegularCotangentCechDZero (d : InvariantDivisor) :
    ToricCotangentCechZero R →ₗ[R] ToricCotangentCechOne R where
  toFun c i j :=
    (cechChangeFrame R d {i, j} i j (by simp) (by simp) : ChartRing R (cechCommonRays {i, j})) •
        toricRegularCotangentRes R (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp) (c j) -
      toricRegularCotangentRes R (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp) (c i)
  map_add' c b := by
    funext i j
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r c := by
    funext i j
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub]
    rw [smul_comm (cechChangeFrame R d {i, j} i j (by simp) (by simp) : ChartRing R (cechCommonRays {i, j})) r]

def toricRegularCotangentCechDOne (d : InvariantDivisor) :
    ToricCotangentCechOne R →ₗ[R] ToricCotangentCechTwo R where
  toFun c i j k :=
    (cechChangeFrame R d {i, j, k} i j (by simp) (by simp) : ChartRing R (cechCommonRays {i, j, k})) •
        toricRegularCotangentRes R (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c j k) -
      toricRegularCotangentRes R (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c i k) +
      toricRegularCotangentRes R (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp) (c i j)
  map_add' c b := by
    funext i j k
    simp only [Pi.add_apply, map_add, smul_add]
    abel
  map_smul' r c := by
    funext i j k
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul, smul_sub, smul_add]
    rw [smul_comm (cechChangeFrame R d {i, j, k} i j (by simp) (by simp) :
      ChartRing R (cechCommonRays {i, j, k})) r]

def toricRegularCotangentFrameZero : ToricCotangentCechZero R →ₗ[R] (Fin 3 → ToricCechCochainZero R) where
  toFun c r i := toricStandardLogCotangent R (cechCommonRays {i}) (c i) r
  map_add' x y := by
    funext r i
    exact congrFun (map_add (toricStandardLogCotangent R (cechCommonRays {i})) (x i) (y i)) r
  map_smul' t x := by
    funext r i
    exact congrFun ((toricStandardLogCotangent R (cechCommonRays {i})).restrictScalars R |>.map_smul t (x i)) r

def toricRegularCotangentFrameOne : ToricCotangentCechOne R →ₗ[R] (Fin 3 → ToricCechCochainOne R) where
  toFun c r i j := toricStandardLogCotangent R (cechCommonRays {i, j}) (c i j) r
  map_add' x y := by
    funext r i j
    exact congrFun (map_add (toricStandardLogCotangent R (cechCommonRays {i, j})) (x i j) (y i j)) r
  map_smul' t x := by
    funext r i j
    exact congrFun ((toricStandardLogCotangent R (cechCommonRays {i, j})).restrictScalars R |>.map_smul t (x i j)) r

def toricRegularCotangentFrameTwo : ToricCotangentCechTwo R →ₗ[R] (Fin 3 → ToricCechCochainTwo R) where
  toFun c r i j k := toricStandardLogCotangent R (cechCommonRays {i, j, k}) (c i j k) r
  map_add' x y := by
    funext r i j k
    exact congrFun (map_add (toricStandardLogCotangent R (cechCommonRays {i, j, k})) (x i j k) (y i j k)) r
  map_smul' t x := by
    funext r i j k
    exact congrFun ((toricStandardLogCotangent R (cechCommonRays {i, j, k})).restrictScalars R |>.map_smul t (x i j k)) r

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricRegularCotangentFrame_comm_zero (d : InvariantDivisor) (c : ToricCotangentCechZero R) :
    toricRegularCotangentFrameOne R (toricRegularCotangentCechDZero R d c) =
      toricLogCechDZero R d (toricRegularCotangentFrameZero R c) := by
  funext r i j
  simp only [toricRegularCotangentFrameOne, toricRegularCotangentCechDZero, toricRegularCotangentFrameZero,
    toricLogCechDZero, LinearMap.coe_mk, AddHom.coe_mk, toricCechDifferentialZero, map_sub, map_smul,
    toricStandardLogCotangent_restrict, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricRegularCotangentFrame_comm_one (d : InvariantDivisor) (c : ToricCotangentCechOne R) :
    toricRegularCotangentFrameTwo R (toricRegularCotangentCechDOne R d c) =
      toricLogCechDOne R d (toricRegularCotangentFrameOne R c) := by
  funext r i j k
  simp only [toricRegularCotangentFrameTwo, toricRegularCotangentCechDOne, toricRegularCotangentFrameOne,
    toricLogCechDOne, LinearMap.coe_mk, AddHom.coe_mk, toricCechDifferentialOne, map_add, map_sub, map_smul,
    toricStandardLogCotangent_restrict, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

end

end Uniruledness.AbelianCover
