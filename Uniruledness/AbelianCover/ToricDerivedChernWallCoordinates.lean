import Uniruledness.AbelianCover.SchemeLineChernPullback
import Uniruledness.AbelianCover.WallChernTraceAnyAffineCover

/-!
# Actual toric Chern classes measured on the three coordinate walls
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K]

local instance toricDerivedChernWallHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

private abbrev f := toricStructureMap K
private abbrev H := moduleHOne (schemeRelativeCotangentSheaf K (f K))
private abbrev c := wallCurveInclusion K

local instance wallInclusionClosedImmersion (w : WallIndex) : IsClosedImmersion (c K w) :=
  wallCurveInclusion_isClosedImmersion K w

variable {I : Type} [DecidableEq I] [Fintype I] (U : I → (toricScheme K).Opens)
variable (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U)) (hU : iSup U = ⊤)

/-- Evaluate the actual algebraic cotangent class along an invariant wall curve. -/
def toricDerivedWallPairing (w : WallIndex) :
    letI := schemeModuleGroundLinear K (f K)
    H K →ₗ[K] K := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (c K w ≫ f K)
  exact (wallDerivedCotangentTraceOfGround K w (c K w ≫ f K) rfl).comp
    (affineCoverCotangentDerivedHOnePullback K (f K) (c K w) U hA hU)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The geometric Chern class of a toric line bundle pairs with an
invariant wall curve by its actual line bundle degree. -/
theorem toricDerivedWallPairing_chernClass (b : ToricLineBundle K)
    (E : ∀ i, b.toModule.restrict (U i).ι ≅ structureModule (U i).toScheme) (w : WallIndex) :
    toricDerivedWallPairing K U hA hU w
      (schemeLineFrameDerivedChernClass K (f K) b.toModule U hA hU
        (fun i => schemeLineFrameOfTrivialization _ (U i) (E i))) = (b.wallDegree w : K) := by
  letI := schemeModuleGroundLinear K (f K)
  letI := schemeModuleGroundLinear K (c K w ≫ f K)
  letI := b.quasicoherent
  let V (i : I) := c K w ⁻¹ᵁ U i
  have hV : iSup V = ⊤ := by
    apply top_unique
    intro y _
    have hy : c K w y ∈ iSup U := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  have hB (T : Finset I) (hT : T.Nonempty) : IsAffineOpen (T.inf V) := by
    rw [← schemePreimage_cechInf (c K w) U T]
    exact (hA T hT).preimage (c K w)
  let M := (Scheme.Modules.pullback (c K w)).obj b.toModule
  let F := fun i => schemeLineFramePullback (c K w) b.toModule (U i) (E i)
  let D := wallModuleAffineFrame K (maximalChartFramesOfLocalFrames K b.toModule b.localFrames) w
  let L := affineCoverCotangentDerivedHOnePullback K (f K) (c K w) U hA hU
  let t := wallDerivedCotangentTraceOfGround K w (c K w ≫ f K) rfl
  let x := schemeLineFrameDerivedChernClass K (f K) b.toModule U hA hU
    (fun i => schemeLineFrameOfTrivialization _ (U i) (E i))
  change t (L x) = _
  have hL : L x = schemeLineFrameDerivedChernClass K (c K w ≫ f K) M V hB hV F :=
    schemeLineFrameDerivedChernClass_pullback K (f K) (c K w) U b.toModule E hA hB hU hV
  rw [hL]
  exact wallDerivedCotangentTraceOfGround_chernClass K w (c K w ≫ f K) rfl M V hB hV F D

/-- The walls indexed by 0, 9, and 3 give the three coordinates of a toric line bundle. -/
def toricCoordinateWall : Fin 3 → WallIndex := ![0, 9, 3]

/-- Joint evaluation on the three walls dual to the Cartier generators. -/
def toricDerivedWallCoordinates :
    letI := schemeModuleGroundLinear K (f K)
    H K →ₗ[K] (Fin 3 → K) := by
  letI := schemeModuleGroundLinear K (f K)
  exact LinearMap.pi fun i => toricDerivedWallPairing K U hA hU (toricCoordinateWall i)

set_option backward.isDefEq.respectTransparency false in
theorem toricDerivedWallCoordinates_chernClass (b : ToricLineBundle K)
    (E : ∀ i, b.toModule.restrict (U i).ι ≅ structureModule (U i).toScheme) :
    toricDerivedWallCoordinates K U hA hU
      (schemeLineFrameDerivedChernClass K (f K) b.toModule U hA hU
        (fun i => schemeLineFrameOfTrivialization _ (U i) (E i))) =
      ![(b.coordinates.x : K), (b.coordinates.y : K), (b.coordinates.z : K)] := by
  funext j
  change toricDerivedWallPairing K U hA hU (toricCoordinateWall j)
    (schemeLineFrameDerivedChernClass K (f K) b.toModule U hA hU
      (fun i => schemeLineFrameOfTrivialization _ (U i) (E i))) = _
  rw [toricDerivedWallPairing_chernClass]
  have h := b.coordinates_eq_wallDegrees
  fin_cases j
  · exact congrArg (fun u : Ray => (u.x : K)) h.symm
  · exact congrArg (fun u : Ray => (u.y : K)) h.symm
  · exact congrArg (fun u : Ray => (u.z : K)) h.symm

end

end Uniruledness.AbelianCover
