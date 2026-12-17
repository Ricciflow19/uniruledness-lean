import Uniruledness.AbelianCover.NormalizationExceptionalBoundaryPairings

/-!
# The symmetric trilinear curvature product on the adapted atlas
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry MeasureTheory Uniruledness.AppendixA
open scoped ContDiff

noncomputable section

local instance adaptedTrilinearBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance adaptedTrilinearBaseCharZero : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev c (R : NormalizationExceptionalDivisorAtlas) (i : R.indices) := (R.analyticChart i).chart
private abbrev A (R : NormalizationExceptionalDivisorAtlas) := holomorphicAtlasDerivative (c R)
private abbrev Coh (R : NormalizationExceptionalDivisorAtlas) := AtlasDeRhamTwo (c R) (A R)

namespace NormalizationExceptionalDivisorAtlas

variable (R : NormalizationExceptionalDivisorAtlas) (b : Module.Basis (Fin 6) ℝ V)

private theorem ambient_transition (i j : R.indices) (x : V)
    (hx : x ∈ ((c R i).symm.trans (c R j)).source) : AnalyticAt ℂ ((c R i).symm.trans (c R j)) x :=
  (R.analyticChart i).transition_analyticAt (R.analyticChart j) x hx.1 hx.2

/-- Interchanging the last two cohomology classes preserves the curvature pairing. -/
theorem adaptedMixedCurvaturePairing_swap_last (C D H : Coh R) :
    R.adaptedMixedCurvaturePairing b C D H = R.adaptedMixedCurvaturePairing b C H D :=
  atlasDeRhamTwoMixedCurvaturePairing_symm (μ := volume) b (c R) (A R) R.weight R.weight_sum R.weight_support
    (fun i j => (R.weight_smooth i j).of_le (by simp)) (fun i j x hx => (R.ambient_transition i j x hx).contDiffAt)
    (fun i j x hx => (R.ambient_transition i j x hx).differentiableAt.hasFDerivAt) C D H

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed threefold curvature pairing as a curried real trilinear map. -/
def adaptedTrilinearCurvaturePairing : Coh R →ₗ[ℝ] Coh R →ₗ[ℝ] Coh R →ₗ[ℝ] ℝ := by
  let product := R.adaptedMixedCurvaturePairing b
  let L := R.adaptedMixedCurvaturePairingLinear b
  let last (C D : Coh R) : Coh R →ₗ[ℝ] ℝ :=
    { toFun := product C D
      map_add' := fun H H' => by
        change product C D (H + H') = product C D H + product C D H'
        dsimp only [product]
        rw [R.adaptedMixedCurvaturePairing_swap_last b C D (H + H'),
          R.adaptedMixedCurvaturePairing_swap_last b C D H, R.adaptedMixedCurvaturePairing_swap_last b C D H']
        exact (L C D).map_add H H'
      map_smul' := fun r H => by
        change product C D (r • H) = r • product C D H
        dsimp only [product]
        rw [R.adaptedMixedCurvaturePairing_swap_last b C D (r • H), R.adaptedMixedCurvaturePairing_swap_last b C D H]
        exact (L C D).map_smul r H }
  let middle (C : Coh R) : Coh R →ₗ[ℝ] Coh R →ₗ[ℝ] ℝ :=
    { toFun := last C
      map_add' := fun D D' => by
        apply LinearMap.ext
        intro H
        exact (L C H).map_add D D'
      map_smul' := fun r D => by
        apply LinearMap.ext
        intro H
        exact (L C H).map_smul r D }
  exact
    { toFun := middle
      map_add' := fun C C' => by
        apply LinearMap.ext
        intro D
        apply LinearMap.ext
        intro H
        change product (C + C') D H = product C D H + product C' D H
        dsimp only [product]
        rw [R.adaptedMixedCurvaturePairing_swap_first b (C + C') D H,
          R.adaptedMixedCurvaturePairing_swap_first b C D H, R.adaptedMixedCurvaturePairing_swap_first b C' D H]
        exact (L D H).map_add C C'
      map_smul' := fun r C => by
        apply LinearMap.ext
        intro D
        apply LinearMap.ext
        intro H
        change product (r • C) D H = r • product C D H
        dsimp only [product]
        rw [R.adaptedMixedCurvaturePairing_swap_first b (r • C) D H,
          R.adaptedMixedCurvaturePairing_swap_first b C D H]
        exact (L D H).map_smul r C }

/-- Evaluation recovers the integrated mixed product. -/
theorem adaptedTrilinearCurvaturePairing_apply (C D H : Coh R) :
    R.adaptedTrilinearCurvaturePairing b C D H = R.adaptedMixedCurvaturePairing b C D H := rfl

end NormalizationExceptionalDivisorAtlas

end

end Uniruledness.AbelianCover
