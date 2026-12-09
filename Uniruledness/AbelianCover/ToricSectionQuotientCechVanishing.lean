import Uniruledness.AbelianCover.ToricCechZeroCycles
import Uniruledness.AbelianCover.ToricSectionQuotientCechExact

/-!
# Vanishing for negatively twisted toric branch quotients
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (K : Type*) [Field K]

private abbrev negH (k : ℤ) : InvariantDivisor := liftCoordinates ⟨0, 0, -k⟩

private theorem negH_succ_add (k : ℤ) : negH (k + 1) + boundaryDivisor 5 = negH k := by
  funext a
  fin_cases a <;> simp [negH, liftCoordinates, boundaryDivisor] <;> omega

private theorem toricCechDZero_sub (d : InvariantDivisor) (a b : ToricCechCochainZero K) :
    toricCechDifferentialZero K d (a - b) = toricCechDifferentialZero K d a - toricCechDifferentialZero K d b := by
  funext i j
  simp only [toricCechDifferentialZero, Pi.sub_apply, map_sub, mul_sub]
  abel

private theorem toricCechDOne_sub (d : InvariantDivisor) (a b : ToricCechCochainOne K) :
    toricCechDifferentialOne K d (a - b) = toricCechDifferentialOne K d a - toricCechDifferentialOne K d b := by
  funext i j k
  simp only [toricCechDifferentialOne, Pi.sub_apply, map_sub, mul_sub]
  abel

variable (σ : ToricSection K (boundaryDivisor 5))

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A strictly negative twist of a principal branch quotient has no
nonzero compatible section on the common affine faces. -/
theorem negativeHSectionQuotientCech_zero (hσ : σ.toTorus ≠ 0) (k : ℤ) (hk : 0 < k)
    (c : ToricSectionQuotientCechZero K σ)
    (hc : toricSectionQuotientCechDZero K σ (negH k) c = 0) : c = 0 := by
  let d := negH k
  let d' := negH (k + 1)
  have hFrame : d' + boundaryDivisor 5 = d := negH_succ_add k
  obtain ⟨a, ha⟩ := toricSectionQuotientCechProjZero_surjective K σ c
  have hQuot : toricSectionQuotientCechProjOne K σ (toricCechDifferentialZero K d a) = 0 := by
    rw [toricSectionQuotientCechProj_comm_zero, ha, hc]
  obtain ⟨b, hb⟩ := (toricSectionQuotientCech_exact_one K σ _).mp hQuot
  have hClosed : toricCechDifferentialOne K d' b = 0 := by
    apply toricCechSectionMulTwo_injective K σ hσ
    rw [← toricCechSectionMul_comm_one, hFrame, hb]
    funext i j l
    simpa [toricCechSectionMulTwo] using toricCechDifferentialOne_comp_zero K d a i j l
  obtain ⟨u, hu⟩ := negativeHCechFrames_exact_one K (k + 1) (by omega) b
    (fun i j l => congrFun (congrFun (congrFun hClosed i) j) l)
  have hU : toricCechDifferentialZero K d' u = b := funext fun i => funext fun j => hu i j
  let a' := a - toricCechSectionMulZero K σ u
  have ha' : toricCechDifferentialZero K d a' = 0 := by
    change toricCechDifferentialZero K d (a - toricCechSectionMulZero K σ u) = 0
    rw [toricCechDZero_sub, ← hFrame, toricCechSectionMul_comm_zero, hU, hFrame, hb, sub_self]
  have hz : a' = 0 := negativeHCechZero_cocycle_eq_zero K k hk a' ha'
  have hMul : toricSectionQuotientCechProjZero K σ (toricCechSectionMulZero K σ u) = 0 :=
    (toricSectionQuotientCech_exact_zero K σ _).mpr ⟨u, rfl⟩
  have hProj : toricSectionQuotientCechProjZero K σ a' = c := by
    change toricSectionQuotientCechProjZero K σ (a - toricCechSectionMulZero K σ u) = c
    rw [toricSectionQuotientCechProjZero_sub, ha, hMul, sub_zero]
  have hZero : toricSectionQuotientCechProjZero K σ 0 = 0 := by
    funext i
    change Ideal.Quotient.mk _ (0 : ChartRing K (cechCommonRays {i})) = 0
    rw [map_zero]
  rw [hz, hZero] at hProj
  exact hProj.symm

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first Čech cohomology of a strictly negative twist of a principal
branch quotient vanishes by lifting and correcting its cocycles. -/
theorem negativeHSectionQuotientCech_exact_one (hσ : σ.toTorus ≠ 0) (k : ℤ) (hk : 0 < k)
    (c : ToricSectionQuotientCechOne K σ)
    (hc : toricSectionQuotientCechDOne K σ (negH k) c = 0) :
    ∃ u, toricSectionQuotientCechDZero K σ (negH k) u = c := by
  let d := negH k
  let d' := negH (k + 1)
  have hFrame : d' + boundaryDivisor 5 = d := negH_succ_add k
  obtain ⟨a, ha⟩ := toricSectionQuotientCechProjOne_surjective K σ c
  have hQuot : toricSectionQuotientCechProjTwo K σ (toricCechDifferentialOne K d a) = 0 := by
    rw [toricSectionQuotientCechProj_comm_one, ha, hc]
  obtain ⟨b, hb⟩ := (toricSectionQuotientCech_exact_two K σ _).mp hQuot
  have hClosed : toricCechDifferentialTwo K d' b = 0 := by
    apply toricCechSectionMulThree_injective K σ hσ
    rw [← toricCechSectionMul_comm_two, hFrame, hb]
    funext i j l m
    simpa [toricCechSectionMulThree] using toricCechDifferentialTwo_comp_one K d a i j l m
  obtain ⟨u, hu⟩ := negativeHCechFrames_exact_two K (k + 1) (by omega) b
    (fun i j l m => congrFun (congrFun (congrFun (congrFun hClosed i) j) l) m)
  have hU : toricCechDifferentialOne K d' u = b := funext fun i => funext fun j => funext fun l => hu i j l
  let a' := a - toricCechSectionMulOne K σ u
  have ha' : toricCechDifferentialOne K d a' = 0 := by
    change toricCechDifferentialOne K d (a - toricCechSectionMulOne K σ u) = 0
    rw [toricCechDOne_sub, ← hFrame, toricCechSectionMul_comm_one, hU, hFrame, hb, sub_self]
  obtain ⟨p, hp⟩ := negativeHCechFrames_exact_one K k hk a'
    (fun i j l => congrFun (congrFun (congrFun ha' i) j) l)
  have hP : toricCechDifferentialZero K d p = a' := funext fun i => funext fun j => hp i j
  have hMul : toricSectionQuotientCechProjOne K σ (toricCechSectionMulOne K σ u) = 0 :=
    (toricSectionQuotientCech_exact_one K σ _).mpr ⟨u, rfl⟩
  have hProj : toricSectionQuotientCechProjOne K σ a' = c := by
    change toricSectionQuotientCechProjOne K σ (a - toricCechSectionMulOne K σ u) = c
    rw [toricSectionQuotientCechProjOne_sub, ha, hMul, sub_zero]
  refine ⟨toricSectionQuotientCechProjZero K σ p, ?_⟩
  rw [← toricSectionQuotientCechProj_comm_zero, hP, hProj]

end Uniruledness.AbelianCover
