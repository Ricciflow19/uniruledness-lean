import Uniruledness.AbelianCover.ExplicitNormalizationCanonicalCube
import Uniruledness.AbelianCover.NormalizationDerivedBaseWallDegree
import Uniruledness.AbelianCover.SchemeLineChernIsomorphism

/-!
# The first algebraic Chern class of the normalization's canonical cube
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance canonicalChernBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance canonicalChernHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules
local instance canonicalChernMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev g := p K ≫ f K
private abbrev M := schemeCanonicalCube K (g K) 3

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual first Chern class of the canonical cube is purely a
base pullback, with base coordinates `(-3, 0, 2)`. It is independent
of the affine frames used to compute that Chern class. -/
theorem hBranchNormalization_canonicalCube_chernClass_coordinates
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    {I : Type} [DecidableEq I] [Fintype I] (V : I → (Z K).Opens)
    (hB : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf V)) (hV : iSup V = ⊤)
    (E : ∀ i, SchemeLineFrame (M K) (V i)) :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (g K)
    schemeLineFrameDerivedChernClass K (g K) (M K) V hB hV E =
      normalizationDerivedBasePullback K ((toricBaseDivisorCoordinateEquiv K hξ).symm ![-3, 0, 2]) := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  letI : IsFinite (p K) := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : IsSeparated (f K) := toricStructureMap_separated K
  letI : IsSeparated (g K) := inferInstanceAs (IsSeparated (p K ≫ f K))
  let U := toricCechChartOpen K
  let W (i : MaximalChart) := p K ⁻¹ᵁ U i
  have hW : iSup W = ⊤ :=
    (show IsOpenCover U from toricCechChartOpen_iSup K).comap (p K).base.hom
  have hC (T : Finset MaximalChart) (hT : T.Nonempty) : IsAffineOpen (T.inf W) := by
    rw [← schemePreimage_cechInf (p K) U T]
    exact (toricCechIntersection_isAffine K T hT).preimage (p K)
  let d := canonicalCubeBaseDivisor
  let B := cocycleGluedModule K (divisorUnitCocycle K d)
  let A (i : MaximalChart) : B.restrict (U i).ι ≅ structureModule (U i).toScheme :=
    schemeLineTrivializationOfSubopen B (maximalChartInclusion K i)
      (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d) i) (U i) le_rfl
  let N := (Scheme.Modules.pullback (p K)).obj B
  let D (i : MaximalChart) := schemeLineFramePullback (p K) B (U i) (A i)
  obtain ⟨e⟩ := hBranchNormalization_canonicalCube_pullback K hζ
  have hIso : schemeLineFrameDerivedChernClass K (g K) (M K) V hB hV E =
      schemeLineFrameDerivedChernClass K (g K) N W hC hW D :=
    schemeLineDerivedChernClass_eq_of_iso K (g K) V e E W hB hC hV hW D
  have hPull : normalizationDerivedBasePullback K (toricDivisorDerivedChern K d) =
      schemeLineFrameDerivedChernClass K (g K) N W hC hW D :=
    schemeLineFrameDerivedChernClass_pullback K (f K) (p K) U B A (toricCechIntersection_isAffine K)
      hC (toricCechChartOpen_iSup K) hW
  have hDiv : toricDivisorDerivedChern K d = (toricBaseDivisorCoordinateEquiv K hξ).symm ![-3, 0, 2] := by
    apply (toricBaseDivisorCoordinateEquiv K hξ).injective
    rw [LinearEquiv.apply_symm_apply, toricBaseDivisorCoordinateEquiv_toricDivisorDerivedChern]
    change ![((classCoordinates canonicalCubeBaseDivisor).x : K),
        ((classCoordinates canonicalCubeBaseDivisor).y : K),
        ((classCoordinates canonicalCubeBaseDivisor).z : K)] = _
    rw [canonicalCubeBaseDivisor_coordinates]
    norm_num
  rw [hIso, ← hPull, hDiv]

end

end Uniruledness.AbelianCover
