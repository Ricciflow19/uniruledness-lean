import Uniruledness.AbelianCover.ToricCechModuleDifferentials
import Uniruledness.AbelianCover.BranchCharacterCech
import Uniruledness.AbelianCover.NegativeHGlobalSections

/-!
# Transfer of the Cartier Čech calculation to geometric sections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A Čech primitive in the chart-ring coordinates gives a Čech
primitive in the actual section module. -/
theorem toricModuleCechExactOne_of_frames (d : InvariantDivisor)
    (hExact : ∀ b : ToricCechCochainOne K,
      (∀ i j k, toricCechDifferentialOne K d b i j k = 0) →
      ∃ a : ToricCechCochainZero K, ∀ i j, toricCechDifferentialZero K d a i j = b i j)
    (b : ToricModuleCechOne K (cocycleGluedModule K (divisorUnitCocycle K d)))
    (hb : ∀ i j k, toricModuleCechDifferentialOne K b i j k = 0) :
    ∃ a : ToricModuleCechZero K (cocycleGluedModule K (divisorUnitCocycle K d)),
      ∀ i j, toricModuleCechDifferentialZero K a i j = b i j := by
  let F := cocycleGluedModuleChartFrames K (divisorUnitCocycle K d)
  let b₀ := toricModuleCechOneCoordinate K F b
  have hb₀ (i j k : MaximalChart) : toricCechDifferentialOne K d b₀ i j k = 0 := by
    rw [show b₀ = toricModuleCechOneCoordinate K F b from rfl,
      ← toricModuleCechDifferentialOne_coordinate K d b i j k, hb, map_zero]
  obtain ⟨a₀, ha₀⟩ := hExact b₀ hb₀
  let a : ToricModuleCechZero K (cocycleGluedModule K (divisorUnitCocycle K d)) := fun i =>
    (toricCechSectionCoordinate K F {i} (by simp) i (by simp)).symm (a₀ i)
  have ha : toricModuleCechZeroCoordinate K F a = a₀ := by
    funext i
    exact (toricCechSectionCoordinate K F {i} (by simp) i (by simp)).apply_symm_apply (a₀ i)
  refine ⟨a, fun i j => ?_⟩
  apply (toricCechSectionCoordinate K F {i, j} (by simp) i (by simp)).injective
  change toricModuleCechOneCoordinate K F (toricModuleCechDifferentialZero K a) i j = b₀ i j
  rw [toricModuleCechDifferentialZero_coordinate K d a i j, ha]
  exact ha₀ i j

/-- The geometric negative line bundle is Čech exact in degree one on the toric cover. -/
theorem negativeHModuleCech_exact_one (k : ℤ) (hk : 0 < k)
    (b : ToricModuleCechOne K (negativeHLineBundle K k))
    (hb : ∀ i j l, toricModuleCechDifferentialOne K b i j l = 0) :
    ∃ a : ToricModuleCechZero K (negativeHLineBundle K k),
      ∀ i j, toricModuleCechDifferentialZero K a i j = b i j :=
  toricModuleCechExactOne_of_frames K _ (negativeHCechFrames_exact_one K k hk) b hb

/-- The same geometric Čech exactness holds for the Cartier line bundle of every branch character. -/
theorem branchCharacterModuleCech_exact_one (a : CoverCharacter)
    (b : ToricModuleCechOne K (cocycleGluedModule K (divisorUnitCocycle K (branchCharacterDivisor a))))
    (hb : ∀ i j l, toricModuleCechDifferentialOne K b i j l = 0) :
    ∃ c : ToricModuleCechZero K (cocycleGluedModule K (divisorUnitCocycle K (branchCharacterDivisor a))),
      ∀ i j, toricModuleCechDifferentialZero K c i j = b i j :=
  toricModuleCechExactOne_of_frames K _ (branchCharacterCechFrames_exact_one K a) b hb

end Uniruledness.AbelianCover
