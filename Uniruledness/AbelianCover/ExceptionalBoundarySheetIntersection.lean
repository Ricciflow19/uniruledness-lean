import Uniruledness.AbelianCover.ExceptionalBoundaryLiftDisjoint

/-!
# Scheme-theoretic intersections of distinct exceptional sheets
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance distinctExceptionalIntersectionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option backward.isDefEq.respectTransparency false in
/-- The fiber product of two distinct exceptional boundary sheets
over the cover has no points. -/
theorem hBranchExceptionalBoundaryLift_intersection_isEmpty {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3)
    {s t : ExceptionalBoundaryLift K} (hne : s ≠ t) :
    IsEmpty (↥(pullback s.val t.val : Scheme.{u})) := by
  refine ⟨fun x => ?_⟩
  have hSq : pullback.fst s.val t.val ≫ s.val = pullback.snd s.val t.val ≫ t.val := pullback.condition
  have hEq : s.val (pullback.fst s.val t.val x) = t.val (pullback.snd s.val t.val x) := by
    simpa only [Scheme.Hom.comp_apply] using ConcreteCategory.congr_hom hSq x
  exact Set.disjoint_left.mp (hBranchExceptionalBoundaryLift_disjoint K hξ hω hne)
    ⟨pullback.fst s.val t.val x, rfl⟩ ⟨pullback.snd s.val t.val x, hEq.symm⟩

end

end Uniruledness.AbelianCover
