import Uniruledness.AbelianCover.ToricAnalyticLogRay
import Uniruledness.AbelianCover.ToricRegularCotangentCechExact

/-!
# Regular algebraic covectors with constant common logarithmic weight
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- A constant vector that satisfies the boundary conditions of a
Cartier twist is represented by a regular algebraic differential. -/
theorem exists_toricCotangent_constantWeight (d : InvariantDivisor) (i : MaximalChart)
    (J : Finset MaximalChart) (hi : i ∈ J) (v : V)
    (hSupport : v ≠ 0 → ∀ a ∈ cechCommonRays J, 0 ≤ d a)
    (hResidue : ∀ a ∈ cechCommonRays J, d a = 0 → toricAnalyticLogRay a v = 0) :
    ∃ ω : ToricCotangentCechSection ℂ J, ∀ t : Fin 3,
      sectionOnTorus ℂ d i (cechCommonRays J) (toricStandardLogCotangent ℂ (cechCommonRays J) ω t) =
        AddMonoidAlgebra.single 0 (v t) := by
  classical
  by_cases hv : v = 0
  · subst v
    exact ⟨0, fun t => by simp⟩
  let s := cechCommonRays J
  have hs : s ⊆ chartFacets i := fun _ ha => mem_cechCommonRays.mp ha i hi
  let m : characterMonoid s := ⟨divisorLocalCharacter d i, fun a ha => by
    rw [divisorLocalCharacter_pairing d i (hs ha)]
    exact hSupport hv a ha⟩
  let f : Fin 3 → ChartRing ℂ s := fun t => AddMonoidAlgebra.single m (v t)
  have hF (a : Fin 6) :
      toricStandardRayFunctional ℂ s a f = AddMonoidAlgebra.single m (toricAnalyticLogRay a v) := by
    change ((ray a).x : ChartRing ℂ s) * f 0 + ((ray a).y : ChartRing ℂ s) * f 1 +
      ((ray a).z : ChartRing ℂ s) * f 2 = _
    rw [← map_intCast (algebraMap ℂ (ChartRing ℂ s)), ← map_intCast (algebraMap ℂ (ChartRing ℂ s)),
      ← map_intCast (algebraMap ℂ (ChartRing ℂ s))]
    simp only [f, ← Algebra.smul_def, AddMonoidAlgebra.smul_single', toricAnalyticLogRay_apply,
      AddMonoidAlgebra.single_add]
  have hR : toricStandardLogResidueFamily ℂ s f = 0 := by
    funext a
    change boundaryResidueMap ℂ a.property (toricStandardRayFunctional ℂ s a.val f) = _
    rw [hF, boundaryResidueMap_single]
    have hM : rayPairing a.val m.val = d a.val :=
      divisorLocalCharacter_pairing _ i (hs a.property)
    split
    · next hh => simp [hResidue _ a.property (hM.symm.trans hh)]
    · rfl
  obtain ⟨ω, hω⟩ := (toricStandardLogResidueFamily_exact ℂ hs f).mp hR
  refine ⟨ω, fun t => ?_⟩
  change toricStandardLogCotangent ℂ s ω = f at hω
  rw [hω, sectionOnTorus_single]
  change AddMonoidAlgebra.single (divisorLocalCharacter d i - divisorLocalCharacter d i) (v t) = _
  rw [sub_self]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
/-- Constant common logarithmic edge vectors satisfying the regularity
and cocycle equations give a regular algebraic cotangent cocycle. -/
theorem exists_toricCotangentCechOne_constantWeight (d : InvariantDivisor)
    (v : MaximalChart → MaximalChart → V)
    (hClosed : ∀ i j l, v i l = v i j + v j l)
    (hSupport : ∀ i j, v i j ≠ 0 → ∀ a ∈ cechCommonRays {i, j}, 0 ≤ d a)
    (hResidue : ∀ i j a, a ∈ cechCommonRays {i, j} → d a = 0 → toricAnalyticLogRay a (v i j) = 0) :
    ∃ c : ToricCotangentCechOne ℂ, toricRegularCotangentCechDOne ℂ d c = 0 ∧
      ∀ i j t, sectionOnTorus ℂ d i (cechCommonRays {i, j})
        (toricRegularCotangentFrameOne ℂ c t i j) = AddMonoidAlgebra.single 0 (v i j t) := by
  have hLocal (i j : MaximalChart) :=
    exists_toricCotangent_constantWeight d i {i, j} (by simp) (v i j) (hSupport i j) (hResidue i j)
  choose c hc using hLocal
  refine ⟨c, ?_, hc⟩
  apply toricRegularCotangentFrameTwo_injective ℂ
  rw [toricRegularCotangentFrame_comm_one, map_zero]
  funext t i j l
  apply sectionOnTorus_injective ℂ d i (cechCommonRays {i, j, l})
  change sectionOnTorus ℂ d i (cechCommonRays {i, j, l})
    (toricCechDifferentialOne ℂ d (toricRegularCotangentFrameOne ℂ c t) i j l) = _
  rw [toricCechDifferentialOne_toTorus]
  simp only [Pi.zero_apply, map_zero]
  change sectionOnTorus ℂ d j _ (toricStandardLogCotangent ℂ _ (c j l) t) -
    sectionOnTorus ℂ d i _ (toricStandardLogCotangent ℂ _ (c i l) t) +
    sectionOnTorus ℂ d i _ (toricStandardLogCotangent ℂ _ (c i j) t) = 0
  rw [hc j l t, hc i l t, hc i j t]
  have he := congrFun (hClosed i j l) t
  change v i l t = v i j t + v j l t at he
  rw [he, AddMonoidAlgebra.single_add]
  abel

end

end Uniruledness.AbelianCover
