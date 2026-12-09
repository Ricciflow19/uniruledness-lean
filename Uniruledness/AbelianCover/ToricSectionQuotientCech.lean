import Uniruledness.AbelianCover.ToricCechExactnessInFrames
import Uniruledness.AbelianCover.ToricSectionCechEquations

/-!
# Čech cochains in the principal quotients of a toric section
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (R : Type*) [CommRing R]
variable {e : InvariantDivisor} (σ : ToricSection R e)

abbrev ToricSectionQuotientRing (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :=
  ChartRing R (cechCommonRays J) ⧸ toricSectionCechIdeal R σ J i hi

abbrev ToricSectionQuotientCechZero := ∀ i : MaximalChart, ToricSectionQuotientRing R σ {i} i (by simp)

abbrev ToricSectionQuotientCechOne := ∀ i j : MaximalChart, ToricSectionQuotientRing R σ {i, j} i (by simp)

abbrev ToricSectionQuotientCechTwo :=
  ∀ i j k : MaximalChart, ToricSectionQuotientRing R σ {i, j, k} i (by simp)

def toricSectionQuotientCechProjZero (c : ToricCechCochainZero R) : ToricSectionQuotientCechZero R σ :=
  fun i => Ideal.Quotient.mk _ (c i)

def toricSectionQuotientCechProjOne (c : ToricCechCochainOne R) : ToricSectionQuotientCechOne R σ :=
  fun i j => Ideal.Quotient.mk _ (c i j)

def toricSectionQuotientCechProjTwo (c : ToricCechCochainTwo R) : ToricSectionQuotientCechTwo R σ :=
  fun i j k => Ideal.Quotient.mk _ (c i j k)

def toricSectionQuotientCechDZero (d : InvariantDivisor) (c : ToricSectionQuotientCechZero R σ) :
    ToricSectionQuotientCechOne R σ := fun i j =>
  Ideal.Quotient.mk _ (cechChangeFrame R d {i, j} i j (by simp) (by simp) : ChartRing R (cechCommonRays {i, j})) *
      toricSectionCechQuotientRes R σ (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp)
        j i (Finset.mem_singleton_self j) (Finset.mem_insert_self i {j}) (c j) -
    toricSectionCechQuotientRes R σ (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp)
      i i (Finset.mem_singleton_self i) (Finset.mem_insert_self i {j}) (c i)

def toricSectionQuotientCechDOne (d : InvariantDivisor) (c : ToricSectionQuotientCechOne R σ) :
    ToricSectionQuotientCechTwo R σ := fun i j k =>
  Ideal.Quotient.mk _ (cechChangeFrame R d {i, j, k} i j (by simp) (by simp) :
    ChartRing R (cechCommonRays {i, j, k})) *
      toricSectionCechQuotientRes R σ (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)
        j i (Finset.mem_insert_self j {k}) (Finset.mem_insert_self i {j, k}) (c j k) -
    toricSectionCechQuotientRes R σ (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp)
      i i (Finset.mem_insert_self i {k}) (Finset.mem_insert_self i {j, k}) (c i k) +
    toricSectionCechQuotientRes R σ (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp)
      i i (Finset.mem_insert_self i {j}) (Finset.mem_insert_self i {j, k}) (c i j)

theorem toricSectionQuotientCechProjZero_surjective :
    Function.Surjective (toricSectionQuotientCechProjZero R σ) := by
  intro c
  choose a ha using fun i : MaximalChart => Ideal.Quotient.mk_surjective (c i)
  exact ⟨a, funext ha⟩

theorem toricSectionQuotientCechProjOne_surjective :
    Function.Surjective (toricSectionQuotientCechProjOne R σ) := by
  intro c
  choose a ha using fun i j : MaximalChart => Ideal.Quotient.mk_surjective (c i j)
  exact ⟨a, funext fun i => funext fun j => ha i j⟩

set_option backward.isDefEq.respectTransparency false in
theorem toricSectionQuotientCechProj_comm_zero (d : InvariantDivisor) (c : ToricCechCochainZero R) :
    toricSectionQuotientCechProjOne R σ (toricCechDifferentialZero R d c) =
      toricSectionQuotientCechDZero R σ d (toricSectionQuotientCechProjZero R σ c) := by
  funext i j
  simp only [toricSectionQuotientCechProjOne, toricCechDifferentialZero, toricSectionQuotientCechDZero,
    toricSectionQuotientCechProjZero, toricSectionCechQuotientRes_mk, map_sub, map_mul]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricSectionQuotientCechProj_comm_one (d : InvariantDivisor) (c : ToricCechCochainOne R) :
    toricSectionQuotientCechProjTwo R σ (toricCechDifferentialOne R d c) =
      toricSectionQuotientCechDOne R σ d (toricSectionQuotientCechProjOne R σ c) := by
  funext i j k
  simp only [toricSectionQuotientCechProjTwo, toricCechDifferentialOne, toricSectionQuotientCechDOne,
    toricSectionQuotientCechProjOne, toricSectionCechQuotientRes_mk, map_add, map_sub, map_mul]

/-- The first two differentials form a complex on the twisted principal
quotients of the face rings. -/
theorem toricSectionQuotientCechDOne_comp_zero (d : InvariantDivisor) (c : ToricSectionQuotientCechZero R σ) :
    toricSectionQuotientCechDOne R σ d (toricSectionQuotientCechDZero R σ d c) = 0 := by
  obtain ⟨a, rfl⟩ := toricSectionQuotientCechProjZero_surjective R σ c
  rw [← toricSectionQuotientCechProj_comm_zero, ← toricSectionQuotientCechProj_comm_one]
  funext i j k
  change Ideal.Quotient.mk _ (toricCechDifferentialOne R d (toricCechDifferentialZero R d a) i j k) = 0
  rw [toricCechDifferentialOne_comp_zero, map_zero]

end

end Uniruledness.AbelianCover
