import Uniruledness.AbelianCover.BranchAlgebraLocalization
import Uniruledness.AbelianCover.ExplicitToricNormalizationCharacterCharts
import Uniruledness.AppendixA.ToricFaceIntersections

/-!
# Normal character algebras on the common affine faces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance faceNormalBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance faceNormalMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

set_option backward.isDefEq.respectTransparency false in
/-- The character model on any face is the normal localization of the
character model on a maximal chart that contains it. -/
theorem hBranchFace_characterNormal (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    IsIntegrallyClosed (BranchAlgebra (restrictChartRing K hi ∘ hBranchChartSections K i)) := by
  let A := ChartRing K (chartFacets i)
  let B := ChartRing K s.val
  let t := hBranchChartSections K i
  let α := (affineChartFunctionFieldMap (maximalChartInclusion K i)).hom
  let e : BranchAlgebra (α ∘ t) ≃ₐ[(toricScheme K).functionField] KummerField (hBranchRatio K) :=
    hBranchGenericFiberEquiv K i hζ
  letI : IsDomain (BranchAlgebra t) := Function.Injective.isDomain
    (e.toRingHom.comp (branchAlgebraMap α t))
    (e.injective.comp (branchAlgebraMap_injective α t
      (affineChartFunctionFieldMap_injective (maximalChartInclusion K i))))
  letI : IsIntegrallyClosed (BranchAlgebra t) := hBranchChartSections_characterNormal K i hζ
  letI : Algebra A B := (restrictChartRing K hi).toRingHom.toAlgebra
  let z := faceMonomial K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) s.val
  letI : IsLocalization.Away z B := faceIsLocalization K Finset.Subset.rfl hi
  have hinj : Function.Injective (algebraMap A B) := restrictChartRing_injective K hi
  have hz : z ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
  let u := algebraMap A (BranchAlgebra t) z
  have hu : u ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : BranchAlgebra t => branchAlgebraCoordinates t x 0) h
    change (Finsupp.single 0 z : CoverCharacter →₀ A) 0 = 0 at h0
    exact hz (by simpa using h0)
  let C := BranchAlgebra (algebraMap A B ∘ t)
  letI : Algebra (BranchAlgebra t) C := (branchAlgebraMap (algebraMap A B) t).toAlgebra
  letI : IsLocalization.Away u C := branchAlgebraMap_isLocalizationAway z hinj t
  exact isIntegrallyClosed_of_isLocalization C (Submonoid.powers u)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hu)

end Uniruledness.AbelianCover
