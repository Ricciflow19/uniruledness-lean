import Uniruledness.AbelianCover.ToricRegularCotangentCech
import Uniruledness.AppendixA.WallTransitions

/-!
# The ring maps from toric Čech charts to a wall
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private theorem chartFacets_subset_cechSingleton (i : MaximalChart) :
    chartFacets i ⊆ cechCommonRays {i} := by
  intro a ha
  refine mem_cechCommonRays.mpr fun j hj => ?_
  obtain rfl := Finset.mem_singleton.mp hj
  exact ha

private theorem wallRays_subset_cechPair (w : WallIndex) :
    wallRays w ⊆ cechCommonRays {wallChart w 0, wallChart w 1} := by
  intro a ha
  refine mem_cechCommonRays.mpr fun j hj => ?_
  rcases Finset.mem_insert.mp hj with rfl | hj
  · exact wallRays_subset_chart w 0 ha
  · obtain rfl := Finset.mem_singleton.mp hj
    exact wallRays_subset_chart w 1 ha

/-- The evaluation on a wall's affine chart, starting on the
corresponding toric Čech chart. -/
def toricWallAffineCechEvaluation (w : WallIndex) (e : Fin 2) :
    ChartRing K (cechCommonRays {wallChart w e}) →ₐ[K] Polynomial K :=
  (wallChartEvaluation K w e).comp (restrictChartRing K (chartFacets_subset_cechSingleton _))

/-- The evaluation on the Laurent overlap, starting on the toric
Čech intersection of the two wall charts. -/
def toricWallLaurentCechEvaluation (w : WallIndex) :
    ChartRing K (cechCommonRays {wallChart w 0, wallChart w 1}) →ₐ[K] LaurentPolynomial K :=
  (wallOverlapEvaluation K w).comp (restrictChartRing K (wallRays_subset_cechPair w))

/-- Restriction from the affine wall coordinates to their Laurent overlap. -/
def wallLaurentAffineEvaluation (e : Fin 2) : Polynomial K →ₐ[K] LaurentPolynomial K :=
  if e = 0 then Polynomial.toLaurentAlg
  else LaurentPolynomial.invert.toAlgHom.comp Polynomial.toLaurentAlg

theorem wallCechChart_mem_pair (w : WallIndex) (e : Fin 2) :
    wallChart w e ∈ ({wallChart w 0, wallChart w 1} : Finset MaximalChart) := by
  fin_cases e <;> simp

set_option backward.isDefEq.respectTransparency false in
theorem toricWallAffineCechEvaluation_restrict (w : WallIndex) (e : Fin 2) :
    (toricWallLaurentCechEvaluation K w).comp
        (restrictCechFace K (Finset.singleton_subset_iff.mpr (wallCechChart_mem_pair w e))) =
      (wallLaurentAffineEvaluation K e).comp (toricWallAffineCechEvaluation K w e) := by
  let J : Finset MaximalChart := {wallChart w 0, wallChart w 1}
  let i := wallChart w e
  let h₀ := chartFacets_subset_cechSingleton i
  let h₁ := wallRays_subset_chart w e
  let h₂ := wallRays_subset_cechPair w
  let h₃ : cechCommonRays J ⊆ cechCommonRays {i} :=
    fun a ha => mem_cechCommonRays.mpr fun j hj => by
      obtain rfl := Finset.mem_singleton.mp hj
      exact mem_cechCommonRays.mp ha i (wallCechChart_mem_pair w e)
  have hMap : (wallOverlapEvaluation K w).comp (restrictChartRing K h₁) =
      (wallLaurentAffineEvaluation K e).comp (wallChartEvaluation K w e) := by
    fin_cases e
    · exact wallOverlapEvaluation_left K w
    · exact wallOverlapEvaluation_right K w
  change ((wallOverlapEvaluation K w).comp (restrictChartRing K h₂)).comp
      (restrictChartRing K h₃) =
    (wallLaurentAffineEvaluation K e).comp ((wallChartEvaluation K w e).comp (restrictChartRing K h₀))
  apply AlgHom.ext
  intro a
  change wallOverlapEvaluation K w (restrictChartRing K h₂ (restrictChartRing K h₃ a)) =
    wallLaurentAffineEvaluation K e (wallChartEvaluation K w e (restrictChartRing K h₀ a))
  calc
    _ = wallOverlapEvaluation K w (restrictChartRing K (h₂.trans h₃) a) :=
      congrArg (wallOverlapEvaluation K w) (DFunLike.congr_fun (restrictChartRing_comp K h₃ h₂) a).symm
    _ = wallOverlapEvaluation K w (restrictChartRing K h₁ (restrictChartRing K h₀ a)) :=
      congrArg (wallOverlapEvaluation K w) (DFunLike.congr_fun (restrictChartRing_comp K h₀ h₁) a)
    _ = _ := DFunLike.congr_fun hMap (restrictChartRing K h₀ a)

theorem toricWallLaurentCechEvaluation_transition (d : InvariantDivisor) (w : WallIndex) :
    Units.map (toricWallLaurentCechEvaluation K w).toMonoidHom
        (cechChangeFrame K d {wallChart w 0, wallChart w 1}
          (wallChart w 0) (wallChart w 1) (by simp) (by simp)) =
      wallDivisorTransition K d w := by
  let J : Finset MaximalChart := {wallChart w 0, wallChart w 1}
  let h₀ : cechCommonRays J ⊆ chartFacets (wallChart w 0) :=
    fun a ha => mem_cechCommonRays.mp ha _ (by simp [J])
  let h₁ : cechCommonRays J ⊆ chartFacets (wallChart w 1) :=
    fun a ha => mem_cechCommonRays.mp ha _ (by simp [J])
  let h₂ := wallRays_subset_cechPair w
  change Units.map (wallOverlapEvaluation K w).toMonoidHom
    (Units.map (restrictChartRing K h₂).toMonoidHom (divisorTransition K d h₀ h₁)) = _
  rw [divisorTransition_restrict] <;> rfl

end

end Uniruledness.AbelianCover
