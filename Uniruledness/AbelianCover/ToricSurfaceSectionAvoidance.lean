import Uniruledness.AbelianCover.ToricGlobalSectionNonvanishing
import Uniruledness.AbelianCover.RationalFunctionUnitLocus
import Uniruledness.AbelianCover.ToricIntegralClosedSurface

/-!
# A common nef section meeting a rational function properly on a surface
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] (b : ToricLineBundle K)

/-- Nonvanishing of a toric line section at an actual scheme point. -/
def toricSectionNonvanishesAt (s : Γ(b.toModule,⊤)) (y : toricScheme K) : Prop :=
  (toricScheme K).evaluation (toricMaximalChartOpen K (toricPointChartIndex K y)) y
    (toricPointChartIndex_mem K y)
    (lineFrameGlobalCoefficient (toricMaximalChartLineFrame K b (toricPointChartIndex K y)) s) ≠ 0

variable [CharZero K] [IsAlgClosed K] (S : ToricIntegralClosedSurface K)

local instance surfaceIntegral : IsIntegral S.toScheme := S.integral
local instance surfaceNoetherian : IsNoetherian S.toScheme := S.noetherian

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- There is a common toric section nonzero on the surface and
nonvanishing at every codimension-one point where the rational
function fails to be a local unit. -/
theorem exists_toricSurfaceSection_avoiding_nonunits
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)
    (v : S.toScheme.functionField) (hv : v ≠ 0) :
    ∃ s : Γ(b.toModule,⊤),
      toricSectionNonvanishesAt K b s (S.inclusion (genericPoint S.toScheme)) ∧
      ∀ y : S.toScheme, coheight y = 1 → ¬rationalFunctionUnitAt v y →
        toricSectionNonvanishesAt K b s (S.inclusion y) := by
  classical
  let A := {y : S.toScheme | coheight y = 1 ∧ ¬rationalFunctionUnitAt v y}
  have hFinite : A.Finite := rationalFunction_nonunit_codimOne_finite v hv
  let T := insert (S.inclusion (genericPoint S.toScheme))
    (hFinite.toFinset.image S.inclusion)
  obtain ⟨s,hs⟩ := exists_toricNefSection_nonvanishing K b hb T
  refine ⟨s,hs _ (Finset.mem_insert_self _ _),?_⟩
  intro y hy hBad
  exact hs _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨y,hFinite.mem_toFinset.mpr ⟨hy,hBad⟩,rfl⟩))

end

end Uniruledness.AbelianCover
