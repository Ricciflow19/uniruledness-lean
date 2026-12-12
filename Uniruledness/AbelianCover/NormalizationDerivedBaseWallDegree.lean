import Uniruledness.AbelianCover.NormalizationDerivedWallCoordinateSplitting
import Uniruledness.AbelianCover.ExceptionalDivisorDerivedCoordinateBasis
import Uniruledness.AbelianCover.SchemeLineChernPullback
import Uniruledness.AbelianCover.SchemeLineFrameRestrictChart
import Uniruledness.AbelianCover.LiftedWallDegrees

/-!
# Geometric wall degrees of pulled-back toric Chern classes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Uniruledness.AppendixA
open scoped BigOperators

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

local instance wallDegreeChernIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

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

set_option maxRecDepth 2048 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The base Chern representative of a Cartier divisor has its
geometric coordinates in the actual algebraic cotangent group. -/
theorem toricBaseDivisorCoordinateEquiv_toricDivisorDerivedChern
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (d : InvariantDivisor) :
    letI := schemeModuleGroundLinear K (f K)
    toricBaseDivisorCoordinateEquiv K hξ (toricDivisorDerivedChern K d) =
      ![((classCoordinates d).x : K), ((classCoordinates d).y : K), ((classCoordinates d).z : K)] := by
  letI := schemeModuleGroundLinear K (f K)
  let t := divisorUnitCocycle K d
  let b : ToricLineBundle K := ⟨M K d, inferInstance, cocycleGluedModule_hasLocalFrames K t⟩
  have hb : b.coordinates = classCoordinates d :=
    (cocycleGluedModule_lineBundleCoordinates K t).trans (ToricUnitCocycle.coordinates_divisor d)
  change toricDerivedWallCoordinates K (U K) (hA K) (hU K) (toricDivisorDerivedChern K d) = _
  have h := toricDerivedWallCoordinates_chernClass K (U K) (hA K) (hU K) b (E K d)
  change toricDerivedWallCoordinates K (U K) (hA K) (hU K) (toricDivisorDerivedChern K d) = _ at h
  rw [h, hb]

private def coordinateRay (i : Fin 3) : Ray := ![⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩] i

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A lifted coordinate wall reads its base coordinate on every
pulled-back cotangent class, extending the Cartier generator calculation. -/
theorem normalizationDerivedLiftedWallPairing_baseCoordinate
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    {I : Type} [DecidableEq I] [Fintype I] (V : I → (Z K).Opens)
    (hB : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf V)) (hV : iSup V = ⊤)
    (i : Fin 3) (c : wallCurve K (toricCoordinateWall i) ⟶ Z K) [IsAffineHom c]
    (hc : c ≫ p K = wallCurveInclusion K (toricCoordinateWall i)) (v : Fin 3 → K) :
    letI := schemeModuleGroundLinear K (f K)
    letI := schemeModuleGroundLinear K (g K)
    normalizationDerivedLiftedWallPairing K V hB hV (toricCoordinateWall i) c hc
      (normalizationDerivedBasePullback K ((toricBaseDivisorCoordinateEquiv K hξ).symm v)) = v i := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (g K)
  let F := toricBaseDivisorCoordinateEquiv K hξ
  let P := normalizationDerivedBasePullback K
  let T := normalizationDerivedLiftedWallPairing K V hB hV (toricCoordinateWall i) c hc
  let d (j : Fin 3) := liftCoordinates (coordinateRay j)
  let a (j : Fin 3) := toricDivisorDerivedChern K (d j)
  have ha (j : Fin 3) : F (a j) = Pi.single j (1 : K) := by
    change toricBaseDivisorCoordinateEquiv K hξ (toricDivisorDerivedChern K (d j)) = _
    rw [toricBaseDivisorCoordinateEquiv_toricDivisorDerivedChern]
    simp only [d, classCoordinates_lift]
    funext k
    fin_cases j <;> fin_cases k <;> simp [coordinateRay, Pi.single, Function.update]
  have hT (j : Fin 3) : T (P (a j)) = (Pi.single j (1 : K) : Fin 3 → K) i := by
    change normalizationDerivedLiftedWallPairing K V hB hV (toricCoordinateWall i) c hc
      (normalizationDerivedBasePullback K (toricDivisorDerivedChern K (d j))) = _
    rw [normalizationDerivedLiftedWallPairing_toricDivisor, wallNumericalClass_eq_curveClass]
    simp only [d, classCoordinates_lift]
    fin_cases j <;> fin_cases i <;> norm_num [coordinateRay, toricCoordinateWall,
      indexedWallRelation, Ray.dot, Pi.single, Function.update] <;> decide
  have hSum (k : Fin 3) : (∑ j, v j * (Pi.single j (1 : K) : Fin 3 → K) k) = v k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne, Ne.symm hj]
    · simp
  have hv : F.symm v = ∑ j, v j • a j := by
    apply F.injective
    rw [F.apply_symm_apply, map_sum]
    funext k
    simp only [map_smul, ha, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (hSum k).symm
  change T (P (F.symm v)) = v i
  rw [hv, map_sum, map_sum]
  simpa only [map_smul, hT, smul_eq_mul] using hSum i

end

end Uniruledness.AbelianCover
