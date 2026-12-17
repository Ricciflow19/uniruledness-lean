import Uniruledness.AbelianCover.NormalizationCoordinateWallGluing
import Uniruledness.AbelianCover.NormalizationDeckFiberOrbit
import Uniruledness.AbelianCover.ToricVertexChartRaySections
import Uniruledness.AbelianCover.ToricRayZeroComplexCharts
import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryPartitions

/-!
# The intersections of the lifted Q walls with the exceptional sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

noncomputable section

local instance qWallExceptionalBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance qWallExceptionalBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := normalizationComplexPoints
private abbrev G := NormalizationComplexDeckGroup
private abbrev Sheet := ULift CoverCharacter
private abbrev f := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev L := normalizationQWallAffineLift

set_option backward.isDefEq.respectTransparency false in
/-- The Q wall meets the base exceptional divisor only at the first affine origin. -/
theorem normalizationQWallAffineLift_projection_mem_rayZero_iff (e : Fin 2) (z : ℂ) :
    toricComplexPointSupport (normalizationComplexProjection (L e z)) ∈ rayBoundarySet ℂ 0 ↔ e = 0 ∧ z = 0 := by
  rw [normalizationQWallAffineLift_projection]
  change toricComplexPointSupport (toricComplexVertexMap (wallChart 9 e) (wallComplexAffineAxis 9 e z)) ∈
    rayBoundarySet ℂ 0 ↔ _
  fin_cases e
  · change toricComplexPointSupport (toricComplexVertexMap (wallChart 9 0) (wallComplexAffineAxis 9 0 z)) ∈
      rayBoundarySet ℂ 0 ↔ (0 : Fin 2) = 0 ∧ z = 0
    rw [toricComplexVertexMap_rayZero_iff (wallChart 9 0) 0 (by decide), wallComplexAffineAxis_apply]
    have ha : wallAxis 9 0 = 0 := by decide
    simp [ha]
  · change toricComplexPointSupport (toricComplexVertexMap (wallChart 9 1) (wallComplexAffineAxis 9 1 z)) ∈
      rayBoundarySet ℂ 0 ↔ (1 : Fin 2) = 0 ∧ z = 0
    rw [toricComplexVertexMap_mem_rayBoundary_iff, vertexChart_rayEquation_eq_one _ _ (by decide), map_one]
    simp

/-- The deck translates of the two affine parameters of the lifted Q wall. -/
def normalizationQWallDeckAffineLift (g : G) (e : Fin 2) : C(ℂ, Z) :=
  ⟨fun z => g • L e z, (continuous_const_smul g).comp (L e).continuous⟩

theorem normalizationQWallDeckAffineLift_inv (g : G) (z : ℂ) (hz : z ≠ 0) :
    normalizationQWallDeckAffineLift g 0 z = normalizationQWallDeckAffineLift g 1 z⁻¹ :=
  congrArg (g • ·) (normalizationQWallAffineLift_inv z hz)

/-- Every translated lift meets the preimage of the exceptional divisor only at its first origin. -/
theorem normalizationQWallDeckAffineLift_mem_rayZero_iff (g : G) (e : Fin 2) (z : ℂ) :
    f (normalizationComplexPointSupport (normalizationQWallDeckAffineLift g e z)) ∈ rayBoundarySet ℂ 0 ↔
      e = 0 ∧ z = 0 := by
  rw [← toricComplexPointSupport_normalizationProjection]
  change toricComplexPointSupport (normalizationComplexProjection (g • L e z)) ∈ rayBoundarySet ℂ 0 ↔ _
  rw [normalizationComplexDeck_proj]
  exact normalizationQWallAffineLift_projection_mem_rayZero_iff e z

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every exceptional sheet contains the origin of one of the Q-wall lifts. -/
theorem NormalizationExceptionalDivisorAtlas.exists_qWallDeckOrigin (R : NormalizationExceptionalDivisorAtlas) (a : Sheet) :
    ∃ g : G, normalizationComplexPointSupport (normalizationQWallDeckAffineLift g 0 0) ∈ (R.sheet a).ker.support := by
  let q₀ := L 0 0
  let y : toricRayZeroComplexPoints := ⟨normalizationComplexProjection q₀,
    (normalizationQWallAffineLift_projection_mem_rayZero_iff 0 0).mpr ⟨rfl, rfl⟩⟩
  let q := (R.sheetHomeomorph a).symm y
  have hq : normalizationComplexProjection q.val = normalizationComplexProjection q₀ :=
    congrArg Subtype.val ((R.sheetHomeomorph a).apply_symm_apply y)
  let E := normalizationComplexDeckFiberEquiv q₀ (normalizationQWallAffineLift_unramified 0 0)
  obtain ⟨g, hg⟩ := E.surjective ⟨q.val, hq⟩
  have h : normalizationQWallDeckAffineLift g 0 0 = q.val := congrArg Subtype.val hg
  refine ⟨g, ?_⟩
  rw [h]
  exact q.property

end

end Uniruledness.AbelianCover
