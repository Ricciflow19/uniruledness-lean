import Uniruledness.AbelianCover.BranchFrameBaseChange
import Uniruledness.AbelianCover.ExplicitNormalizationFaceRestriction

/-!
# Frame changes of actual normalization section rings
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationFrameChangeBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance normalizationFrameChangeFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance normalizationFrameChangeFaceNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two normal section-ring presentations on a common face differ
by the explicit branch frame equivalence. -/
theorem normalizationFaceSectionEquiv_changeFrame (i j : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (x : Γ(toricKummerCover K (hBranchRatio K),
      (toricKummerCoverMap K (hBranchRatio K)) ⁻¹ᵁ toricFaceOpen K s)) :
    normalizationFaceSectionEquiv K i s hi hζ x =
      branchFrameEquiv (restrictChartRing K hj ∘ hBranchChartSections K j)
        (divisorTransition K (boundaryDivisor 5) hi hj) (normalizationFaceSectionEquiv K j s hj hζ x) := by
  let α := (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
  let b := restrictChartRing K hi ∘ hBranchChartSections K i
  let c := restrictChartRing K hj ∘ hBranchChartSections K j
  let v := divisorTransition K (boundaryDivisor 5) hi hj
  let y := normalizationFaceSectionEquiv K j s hj hζ x
  let χᵢ := hBranchGenericFiberEquiv K i hζ
  let χⱼ := hBranchGenericFiberEquiv K j hζ
  have hv : Units.map α.toMonoidHom v = hBranchGenericTransition K i j :=
    hBranchGenericTransition_face K i j s hi hj
  apply branchAlgebraMap_injective α b (affineChartFunctionFieldMap_injective (toricFaceInclusion K s))
  apply χᵢ.injective
  change χᵢ (branchAlgebraMap α b (normalizationFaceSectionEquiv K i s hi hζ x)) =
    χᵢ (branchAlgebraMap α (scaleBranchSections c v) (branchFrameEquiv c v y))
  calc
    _ = normalizationSectionsToField (toricScheme K) (KummerField (hBranchRatio K)) (toricFaceOpen K s) x :=
      normalizationFaceSectionEquiv_toField K i s hi hζ x
    _ = χⱼ (branchAlgebraMap α c y) := (normalizationFaceSectionEquiv_toField K j s hj hζ x).symm
    _ = χᵢ (branchFrameEquiv (hBranchFunctionFieldValue K j) (hBranchGenericTransition K i j)
        (branchAlgebraMap α c y)) := (hBranchGenericFiberEquiv_frameChange K i j hζ (branchAlgebraMap α c y)).symm
    _ = _ := by
      rw [branchFrameEquiv_baseChange α c v y]
      apply congrArg χᵢ
      apply (branchAlgebraCoordinates (hBranchFunctionFieldValue K i)).injective
      apply Finsupp.ext
      intro a
      change branchAlgebraCoordinates
          (scaleBranchSections (hBranchFunctionFieldValue K j) (hBranchGenericTransition K i j))
          (branchFrameEquiv (hBranchFunctionFieldValue K j) (hBranchGenericTransition K i j)
            (branchAlgebraMap α c y)) a =
        branchAlgebraCoordinates (scaleBranchSections (α ∘ c) (Units.map α.toMonoidHom v))
          (branchFrameEquiv (α ∘ c) (Units.map α.toMonoidHom v) (branchAlgebraMap α c y)) a
      rw [branchFrameEquiv_coordinate, branchFrameEquiv_coordinate, hv] <;> rfl

end Uniruledness.AbelianCover
