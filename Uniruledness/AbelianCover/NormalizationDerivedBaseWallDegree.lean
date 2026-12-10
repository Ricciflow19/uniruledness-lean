import Uniruledness.AbelianCover.NormalizationDerivedWallCoordinateSplitting
import Uniruledness.AbelianCover.SchemeLineChernPullback
import Uniruledness.AbelianCover.SchemeLineFrameRestrictChart
import Uniruledness.AbelianCover.LiftedWallDegrees

/-!
# Geometric wall degrees of pulled-back toric Chern classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

local instance wallDegreeChernHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

private theorem inverseImageCover {X Y : Scheme.{u}} (q : Y ⟶ X) {I : Type}
    (U : I → X.Opens) (hU : iSup U = ⊤) :
    (⨆ i, q ⁻¹ᵁ U i) = ⊤ :=
  (show IsOpenCover U from hU).comap q.base.hom

private theorem inverseImageAffineIntersections {X Y : Scheme.{u}} (q : Y ⟶ X)
    [IsAffineHom q] {I : Type} [DecidableEq I] (U : I → X.Opens)
    (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U))
    (T : Finset I) (hT : T.Nonempty) :
    IsAffineOpen (T.inf fun i => q ⁻¹ᵁ U i) := by
  rw [← schemePreimage_cechInf q U T]
  exact (hA T hT).preimage q

variable (K : Type u) [Field K] [CharZero K]

local instance toricDivisorChernChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

private abbrev f := toricStructureMap K
private abbrev U := toricCechChartOpen K
private abbrev hA := toricCechIntersection_isAffine K
private abbrev hU := toricCechChartOpen_iSup K
private abbrev M (d : InvariantDivisor) := cocycleGluedModule K (divisorUnitCocycle K d)

private def E (d : InvariantDivisor) (i : MaximalChart) :
    (M K d).restrict (U K i).ι ≅ structureModule (U K i).toScheme :=
  schemeLineTrivializationOfSubopen (M K d) (maximalChartInclusion K i)
    (cocycleGluedModuleChartFrames K (divisorUnitCocycle K d) i) (U K i) le_rfl

/-- The derived first Chern class of the actual Cartier divisor module
on the maximal affine cover of the toric base. -/
def toricDivisorDerivedChern (d : InvariantDivisor) :
    moduleHOne (schemeRelativeCotangentSheaf K (f K)) :=
  schemeLineFrameDerivedChernClass K (f K) (M K d) (U K) (hA K) (hU K)
    (fun i => schemeLineFrameOfTrivialization (M K d) (U K i) (E K d i))

local instance wallDegreeChernIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev g := p K ≫ f K

set_option maxRecDepth 2048 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Laurent trace of a pulled-back toric Chern class along an
actual lifted wall is the geometric wall degree of the base divisor. -/
theorem normalizationDerivedLiftedWallPairing_toricDivisor
    {I : Type} [DecidableEq I] [Fintype I] (V : I → (Z K).Opens)
    (hB : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf V)) (hV : iSup V = ⊤)
    (w : WallIndex) (c : wallCurve K w ⟶ Z K) [IsAffineHom c]
    (hc : c ≫ p K = wallCurveInclusion K w) (d : InvariantDivisor) :
    normalizationDerivedLiftedWallPairing K V hB hV w c hc
      (normalizationDerivedBasePullback K (toricDivisorDerivedChern K d)) =
      ((classCoordinates d).dot (wallNumericalClass K w) : K) := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  letI := schemeModuleGroundLinear K (c ≫ g K)
  letI : IsFinite (p K) := toricKummerCoverMap_isFinite K (hBranchRatio K)
  letI : IsSeparated (f K) := toricStructureMap_separated K
  letI : IsSeparated (g K) := inferInstanceAs (IsSeparated (p K ≫ f K))
  let W (i : MaximalChart) := p K ⁻¹ᵁ U K i
  let W' (i : MaximalChart) := c ⁻¹ᵁ W i
  let hW := inverseImageCover (p K) (U K) (hU K)
  let hW' := inverseImageCover c W hW
  let hC := inverseImageAffineIntersections (p K) (U K) (hA K)
  let hC' := inverseImageAffineIntersections c W hC
  let N := (Scheme.Modules.pullback (p K)).obj (M K d)
  let N' := (Scheme.Modules.pullback c).obj N
  let F (i : MaximalChart) := schemeLineTrivializationPullback (p K) (M K d) (U K i) (E K d i)
  let D := pulledBackDivisor_liftedWallFrames K (p K) d w c hc
  let t := wallDerivedCotangentTraceOfGround K w (c ≫ g K) (liftedWall_ground_eq K w (p K) c hc)
  let A := affineCoverCotangentDerivedHOnePullback K (g K) c V hB hV
  let B := affineCoverCotangentDerivedHOnePullback K (g K) c W hC hW
  let x := toricDivisorDerivedChern K d
  let y := schemeLineFrameDerivedChernClass K (g K) N W hC hW
    (fun i => schemeLineFrameOfTrivialization N (W i) (F i))
  let z := schemeLineFrameDerivedChernClass K (c ≫ g K) N' W' hC' hW'
    (fun i => schemeLineFramePullback c N (W i) (F i))
  have hAB : A = B := affineCoverCotangentDerivedHOnePullback_eq_of_covers K (g K) c V W hB hC hV hW
  have hY : normalizationDerivedBasePullback K x = y :=
    schemeLineFrameDerivedChernClass_pullback K (f K) (p K) (U K) (M K d) (E K d) (hA K) hC (hU K) hW
  have hZ : B y = z := schemeLineFrameDerivedChernClass_pullback K (g K) c W N F hC hC' hW hW'
  change t (A (normalizationDerivedBasePullback K x)) = _
  rw [hAB, hY, hZ]
  have ht : t z = (wallLineBundleDegree K D : K) :=
    wallDerivedCotangentTraceOfGround_chernClass K w (c ≫ g K) (liftedWall_ground_eq K w (p K) c hc)
      N' W' hC' hW' (fun i => schemeLineFramePullback c N (W i) (F i)) D
  rw [ht, pulledBackDivisor_liftedWallDegree K (p K) d w c hc D]

end

end Uniruledness.AbelianCover
