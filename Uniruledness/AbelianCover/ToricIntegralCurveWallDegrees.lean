import Uniruledness.AbelianCover.WallCartierSectionDegree

/-!
# The degrees of actual wall curves in the algebraic numerical coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] (w : WallIndex)

local instance toricCurveWallIntegral : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
local instance toricCurveWallProper : IsProper (wallStructureMap K w) := wallStructureMap_proper K w
local instance toricCurveWallNoetherian : IsNoetherian (wallCurve K w) := by
  letI := LocallyOfFiniteType.isLocallyNoetherian (wallStructureMap K w)
  letI := wallCurve_compactSpace K w
  exact AlgebraicGeometry.IsNoetherian.mk
local instance toricCurveWallOpenNonempty (e : Fin 2) : Nonempty (wallAffineCechOpen K w e) :=
  wallAffineCechOpen_nonempty K w e

private abbrev X := wallCurve K w
private abbrev g := wallCurveInclusion K w
private abbrev f := wallStructureMap K w

variable (b : ToricLineBundle K)
variable (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

set_option maxRecDepth 5120 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The intrinsic algebraic degree on an actual wall curve agrees
with the previously computed degree of its geometric line restriction. -/
theorem toricNefCurvePullbackDegree_wall :
    toricNefCurvePullbackDegree K (g K w) (f K w) (wallCurve_coheight_le_one K w) b hb =
      b.wallDegree w := by
  letI := b.quasicoherent
  let M := (Scheme.Modules.pullback (g K w)).obj b.toModule
  let E := wallModuleAffineFrame K (maximalChartFramesOfLocalFrames K b.toModule b.localFrames) w
  obtain ⟨s,hs⟩ := ToricLineBundle.hasNonzeroSection_pullback K b (g K w) hb
  rw [toricNefCurvePullbackDegree_eq K (g K w) (f K w) _ b hb s hs]
  letI (i : ToricNonemptyPullbackChart K (g K w)) :
      Nonempty (toricNonemptyPullbackOpen K (g K w) i) := i.property
  have hD := framedGlobalSectionCartier_toWeilDivisor_eq_of_cover
    (toricNonemptyPullbackOpen K (g K w)) (toricPullbackLineFrame K (g K w) b hb)
    (toricNonemptyPullbackOpen_cover K (g K w))
    (wallAffineCechOpen K w) (wallAffineCechLineFrames K E)
    (wallAffineCechOpen_iSup K w) s hs
  change (toricPullbackSectionCartier K (g K w) b hb s hs).toWeilDivisor =
    (wallFramedSectionCartier K w E s hs).toWeilDivisor at hD
  have hCycle := congrArg Subtype.val hD
  change (toricPullbackSectionCartier K (g K w) b hb s hs).toCycle =
    (wallFramedSectionCartier K w E s hs).toCycle at hCycle
  rw [hCycle,wallFramedSectionCartier_degree K w E s hs]
  rfl

/-- In the three numerical curve coordinates, each wall is the
corresponding toric wall-relation class. -/
theorem toricIntegralCurveDegreeVector_wall (k : Fin 3) :
    toricIntegralCurveDegreeVector K (g K w) (f K w) (wallCurve_coheight_le_one K w) k =
      (toricNefBasisAlgebraicLine K k).coordinates.dot (wallNumericalClass K w) := by
  rw [toricIntegralCurveDegreeVector,toricNefCurvePullbackDegree_wall,ToricLineBundle.wallDegree_eq_pairing]

/-- The three distinguished actual invariant walls realize the
three standard basis vectors of the space of numerical curves. -/
theorem toricIntegralCurveDegreeVector_wall_basis (j : Fin 3) :
    let walls : Fin 3 → WallIndex := ![0,9,3]
    let w := walls j
    toricIntegralCurveDegreeVector K (g K w) (f K w) (wallCurve_coheight_le_one K w) =
      fun k => if k = j then 1 else 0 := by
  classical
  let walls : Fin 3 → WallIndex := ![0,9,3]
  funext k
  rw [toricIntegralCurveDegreeVector_wall,toricNefBasisAlgebraicLine_coordinates,
    wallNumericalClass_eq_curveClass]
  fin_cases j <;> fin_cases k <;> decide

end

end Uniruledness.AbelianCover
