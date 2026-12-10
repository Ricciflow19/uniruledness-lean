import Uniruledness.AbelianCover.ClosedSubschemeIdealOpenRestriction
import Uniruledness.AbelianCover.ExceptionalSheetRestriction
import Uniruledness.AbelianCover.ExceptionalWallCurveLifts
import Uniruledness.AppendixA.PullbackFactorizations

/-!
# Comparing the exceptional ideal with the total boundary ideal along its own wall curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local equality of defining ideals gives the same pulled-back ideal
module along every morphism landing in the open of equality. -/
def pullbackClosedSubschemeIdealIsoOfOpenEquality {X Y : Scheme.{u}} (f : X ⟶ Y)
    (I J : Y.IdealSheafData) (U : Y.Opens) (hf : Set.range f ⊆ U)
    (hEq : I.comap U.ι = J.comap U.ι) :
    (Scheme.Modules.pullback f).obj (closedSubschemeIdealModule I) ≅
      (Scheme.Modules.pullback f).obj (closedSubschemeIdealModule J) := by
  have hRange : Set.range f ⊆ Set.range U.ι := by
    rw [← Scheme.Hom.coe_opensRange U.ι, U.opensRange_ι]
    exact hf
  let g := IsOpenImmersion.lift U.ι f hRange
  have hg : g ≫ U.ι = f := IsOpenImmersion.lift_fac U.ι f hRange
  let M := closedSubschemeIdealModule I
  let N := closedSubschemeIdealModule J
  let e : M.restrict U.ι ≅ N.restrict U.ι :=
    closedSubschemeIdealModuleRestrictIso U.ι I ≪≫
      eqToIso (congrArg closedSubschemeIdealModule hEq) ≪≫
        (closedSubschemeIdealModuleRestrictIso U.ι J).symm
  let E := ((Scheme.Modules.restrictFunctorIsoPullback U.ι).app M).symm ≪≫
    e ≪≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).app N
  exact pullbackFactorization g U.ι f hg M ≪≫
    (Scheme.Modules.pullback g).mapIso E ≪≫ (pullbackFactorization g U.ι f hg N).symm

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

local instance exceptionalWallSelfIdealIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a lifted exceptional wall curve, the ideal module of its own
sheet agrees with the ideal module of the full boundary preimage. -/
theorem hBranchNormalization_exceptionalWallIdealSelfComparison {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
    {ω : (toricScheme K).functionField} (hω : IsPrimitiveRoot ω 3) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    let I := (rayBoundaryIdeal K 0).comap p
    ∃ (s : ULift.{u} CoverCharacter → (rayBoundary K 0 ⟶ Z))
      (c : ULift.{u} CoverCharacter → (wallCurve K 0 ⟶ Z)),
      (∀ g, IsClosedImmersion (s g)) ∧
      (∀ g, IsClosedImmersion (c g)) ∧
      (∀ g, c g ≫ p = wallCurveInclusion K 0) ∧
      ∀ g, Nonempty ((Scheme.Modules.pullback (c g)).obj (closedSubschemeIdealModule (s g).ker) ≅
        (Scheme.Modules.pullback (c g)).obj (closedSubschemeIdealModule I)) := by
  obtain ⟨s, hs, hBase, hLocal⟩ := hBranchNormalization_exceptionalSheetRestriction K hζ hω
  have hRay : (0 : Fin 6) ∈ wallRays (0 : WallIndex) := by decide
  let j := wallCurveRayBoundaryMap K 0 0 hRay
  letI : IsClosedImmersion j := wallCurveRayBoundaryMap_isClosedImmersion K 0 0 hRay
  let c (g : ULift.{u} CoverCharacter) := j ≫ s g
  refine ⟨s, c, hs, ?_, ?_, ?_⟩
  · intro g
    letI : IsClosedImmersion (s g) := hs g
    exact inferInstanceAs (IsClosedImmersion (j ≫ s g))
  · intro g
    change (j ≫ s g) ≫ _ = _
    rw [Category.assoc, hBase g]
    exact wallCurveRayBoundaryMap_comp K 0 0 hRay
  · intro g
    obtain ⟨U, hU, hEq⟩ := hLocal g
    have hContains : Set.range (c g) ⊆ U := by
      rintro _ ⟨x, rfl⟩
      exact hU ⟨j x, rfl⟩
    exact ⟨pullbackClosedSubschemeIdealIsoOfOpenEquality (c g) _ _ U hContains hEq⟩

end

end Uniruledness.AbelianCover
