import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Uniruledness.AbelianCover.AffineCoverModuleHOne
import Uniruledness.AbelianCover.ExplicitComplexKummerCover
import Uniruledness.AbelianCover.NormalizationModuleCechOneExact
import Uniruledness.AbelianCover.StructureModuleExtensions

/-!
# Vanishing of the first structure-module cohomology of the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Uniruledness.AppendixA

universe u

local instance normalizationHOne_hasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationHOne_baseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance normalizationHOne_chartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4700000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first derived global sections of the structure module of the
degree-27 normalization vanish. The finite morphism makes its pullback
chart cover affine, and the Čech calculation splits every extension. -/
theorem normalization_structureModule_HOne {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) :
    Subsingleton (moduleHOne (structureModule (toricKummerCover K (hBranchRatio K)))) := by
  let Z := toricKummerCover K (hBranchRatio K)
  let f := toricKummerCoverMap K (hBranchRatio K)
  let U (i : MaximalChart) : Z.Opens := f ⁻¹ᵁ toricCechChartOpen K i
  letI : IsFinite f := toricKummerCoverMap_isFinite K (hBranchRatio K)
  have hU (i : MaximalChart) : IsAffineOpen (U i) := by
    letI : IsAffine (faceScheme K (chartFacets i)) :=
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartRing K (chartFacets i)))))
    exact (isAffineOpen_opensRange (maximalChartInclusion K i)).preimage f
  have hBaseCover : IsOpenCover (toricCechChartOpen K) := toricCechChartOpen_iSup K
  have hCover : (⨆ i, U i) = ⊤ := hBaseCover.comap f.base.hom
  let j (i : MaximalChart) : Spec Γ(Z, U i) ⟶ Z := (hU i).fromSpec
  letI (i : MaximalChart) : IsOpenImmersion (j i) :=
    inferInstanceAs (IsOpenImmersion (hU i).fromSpec)
  have hImage : (fun i => j i ''ᵁ (⊤ : (Spec Γ(Z, U i)).Opens)) = U := by
    funext i
    rw [Scheme.Hom.image_top_eq_opensRange, show (j i).opensRange = U i from (hU i).opensRange_fromSpec]
  letI : (structureModule Z).IsQuasicoherent := structureModule_isQuasicoherent Z
  refine moduleHOne_subsingleton_of_affineCover (structureModule Z)
    (fun N l r hzero h => structureModule_extension_isQuasicoherent l r hzero h)
    (fun i => Γ(Z, U i)) j ?_ ?_
  · rw [hImage]
    exact hCover
  · rw [hImage]
    exact normalization_structureModule_moduleCechOneExact K hζ

/-- The unconditional vanishing statement for the complex cover in the paper. -/
theorem hBranchComplexKummer_structureModule_HOne :
    letI := hBranchToricFunctionField_charZero ℂ
    Subsingleton (moduleHOne (structureModule (toricKummerCover ℂ (hBranchRatio ℂ)))) := by
  letI := hBranchToricFunctionField_charZero ℂ
  exact normalization_structureModule_HOne ℂ hBranchComplexCubeRoot_primitive

end Uniruledness.AbelianCover
