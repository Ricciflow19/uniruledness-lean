import Uniruledness.AbelianCover.ExceptionalSheetAffineFrames
import Uniruledness.AbelianCover.SchemeLineDerivedChernClass
import Uniruledness.AbelianCover.SeparatedAffineCoverIntersections
import Uniruledness.AppendixA.ToricSeparated

/-!
# Derived cotangent classes of all exceptional divisors on one cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalClassBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance exceptionalClassHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exceptional divisor classes have simultaneous representatives
in the algebraic first cohomology of the cotangent sheaf. Each is the
negative of the logarithmic transition class of its defining ideal. -/
theorem hBranchNormalization_exceptionalSheetDerivedChernClasses
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let f := p ≫ toricStructureMap K
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z)) (n : ℕ)
      (U : Fin n → Z.Opens) (ρ : Fin n → MaximalChart),
      (∀ g, IsClosedImmersion (s g)) ∧ (∀ g, s g ≫ p = rayBoundaryInclusion K 0) ∧
      (∀ i, U i ≤ p ⁻¹ᵁ toricCechChartOpen K (ρ i)) ∧
      ∃ (hU : iSup U = ⊤) (hAff : ∀ J : Finset (Fin n), J.Nonempty → IsAffineOpen (J.inf U))
        (E : ∀ g i, SchemeLineFrame (closedSubschemeIdealModule (s g).ker) (U i)),
        ∃ a : ULift.{u} CoverCharacter → moduleHOne (schemeRelativeCotangentSheaf K f),
          ∀ g, a g = -schemeLineFrameDerivedChernClass K f
            (closedSubschemeIdealModule (s g).ker) U hAff hU (E g) := by
  let p := toricKummerCoverMap K (hBranchRatio K)
  let f := p ≫ toricStructureMap K
  letI : IsFinite p := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : IsSeparated (toricStructureMap K) := toricStructureMap_separated K
  letI : IsSeparated f := inferInstanceAs (IsSeparated (p ≫ toricStructureMap K))
  obtain ⟨s, n, U, ρ, hs, hp, hU, hAff, hRef, hFrames⟩ :=
    hBranchNormalization_exceptionalSheetAffineFrames K hξ hω
  let E (g : ULift.{u} CoverCharacter) (i : Fin n) :
      SchemeLineFrame (closedSubschemeIdealModule (s g).ker) (U i) :=
    schemeLineFrameOfTrivialization _ (U i) (Classical.choice (hFrames g i))
  let hA := isAffineOpen_finsetInf_of_separated f U hAff
  exact ⟨s, n, U, ρ, hs, hp, hRef, hU, hA, E,
    fun g => -schemeLineFrameDerivedChernClass K f _ U hA hU (E g), fun _ => rfl⟩

end

end Uniruledness.AbelianCover
