import Uniruledness.AbelianCover.ClosedSubschemeIdealModule
import Uniruledness.AbelianCover.ExceptionalBoundaryLiftDisjoint
import Uniruledness.AbelianCover.SchemeLineChernIsomorphism
import Uniruledness.AppendixA.ToricSeparated

/-!
# The sheets giving distinct derived Chern classes are pairwise disjoint
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u v

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalChernDistinctIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance exceptionalChernDistinctHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := p K ≫ toricStructureMap K
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf K (f K))
private abbrev M (s : ExceptionalBoundaryLift K) := closedSubschemeIdealModule s.val.ker

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8700000 in
set_option backward.isDefEq.respectTransparency false in
/-- If the actual derived Chern classes of exceptional defining ideals
are distinct, their associated geometric sheets are pairwise disjoint. -/
theorem exceptionalChernClassSheets_pairwiseDisjoint
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3)
    {G : Type v} {I : Type} [DecidableEq I] [Fintype I]
    (s : G → ExceptionalBoundaryLift K) (U : I → (Z K).Opens)
    (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U)) (hU : iSup U = ⊤)
    (E : ∀ g i, SchemeLineFrame (M K (s g)) (U i)) (a : G → H K)
    (ha : ∀ g, a g = -schemeLineFrameDerivedChernClass K (f K) (M K (s g)) U hA hU (E g))
    (hInj : Function.Injective a) :
    Pairwise (fun g h => Disjoint (Set.range (s g).val) (Set.range (s h).val)) := by
  letI := schemeModuleGroundLinear K (f K)
  letI : IsFinite (p K) := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : IsSeparated (toricStructureMap K) := toricStructureMap_separated K
  letI : IsSeparated (f K) := inferInstanceAs (IsSeparated (p K ≫ toricStructureMap K))
  intro g h hne
  apply hBranchExceptionalBoundaryLift_disjoint K hξ hω
  intro hs
  apply hne (hInj ?_)
  let e : M K (s g) ≅ M K (s h) := eqToIso (congrArg (M K) hs)
  rw [ha g, ha h]
  exact congrArg Neg.neg (schemeLineDerivedChernClass_eq_of_iso K (f K) U e (E g) U
    hA hA hU hU (E h))

end

end Uniruledness.AbelianCover
