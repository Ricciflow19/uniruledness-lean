import Uniruledness.AbelianCover.ToricCechSectionMultiplication
import Uniruledness.AbelianCover.ToricSectionQuotientCech

/-!
# Degreewise exactness on the twisted principal quotient cochains
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]
variable {e : InvariantDivisor} (σ : ToricSection R e)

theorem toricSectionQuotientCechProjZero_sub (c b : ToricCechCochainZero R) :
    toricSectionQuotientCechProjZero R σ (c - b) =
      toricSectionQuotientCechProjZero R σ c - toricSectionQuotientCechProjZero R σ b := by
  funext i
  exact map_sub (Ideal.Quotient.mk _) (c i) (b i)

theorem toricSectionQuotientCechProjOne_sub (c b : ToricCechCochainOne R) :
    toricSectionQuotientCechProjOne R σ (c - b) =
      toricSectionQuotientCechProjOne R σ c - toricSectionQuotientCechProjOne R σ b := by
  funext i j
  exact map_sub (Ideal.Quotient.mk _) (c i j) (b i j)

theorem toricSectionQuotientCech_exact_zero (c : ToricCechCochainZero R) :
    toricSectionQuotientCechProjZero R σ c = 0 ↔ ∃ b, toricCechSectionMulZero R σ b = c := by
  constructor
  · intro h
    have hLift (i : MaximalChart) :=
      (toricSectionCechEquation_exact R σ {i} i (by simp) (c i)).mp (congrFun h i)
    choose b hb using hLift
    exact ⟨b, funext hb⟩
  · rintro ⟨b, rfl⟩
    funext i
    exact (toricSectionCechEquation_exact R σ {i} i (by simp) _).mpr ⟨b i, rfl⟩

theorem toricSectionQuotientCech_exact_one (c : ToricCechCochainOne R) :
    toricSectionQuotientCechProjOne R σ c = 0 ↔ ∃ b, toricCechSectionMulOne R σ b = c := by
  constructor
  · intro h
    have hLift (i j : MaximalChart) :=
      (toricSectionCechEquation_exact R σ {i, j} i (by simp) (c i j)).mp (congrFun (congrFun h i) j)
    choose b hb using hLift
    exact ⟨b, funext fun i => funext fun j => hb i j⟩
  · rintro ⟨b, rfl⟩
    funext i j
    exact (toricSectionCechEquation_exact R σ {i, j} i (by simp) _).mpr ⟨b i j, rfl⟩

set_option maxHeartbeats 900000 in
theorem toricSectionQuotientCech_exact_two (c : ToricCechCochainTwo R) :
    toricSectionQuotientCechProjTwo R σ c = 0 ↔ ∃ b, toricCechSectionMulTwo R σ b = c := by
  constructor
  · intro h
    have hLift (i j k : MaximalChart) :=
      (toricSectionCechEquation_exact R σ {i, j, k} i (by simp) (c i j k)).mp
        (congrFun (congrFun (congrFun h i) j) k)
    choose b hb using hLift
    exact ⟨b, funext fun i => funext fun j => funext fun k => hb i j k⟩
  · rintro ⟨b, rfl⟩
    funext i j k
    exact (toricSectionCechEquation_exact R σ {i, j, k} i (by simp) _).mpr ⟨b i j k, rfl⟩

end Uniruledness.AbelianCover
