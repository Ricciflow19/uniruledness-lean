import Uniruledness.AbelianCover.WallFrameCartierTransitions
import Uniruledness.AbelianCover.CotangentCechLineFrames
import Uniruledness.AbelianCover.WallDerivedCotangentTrace
import Uniruledness.AppendixA.WallSectionDegrees

/-!
# The Laurent trace of a geometric wall line's first Chern class
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] {w : WallIndex} {M : (wallCurve K w).Modules}

local instance wallChernAffineImmersion (e : Fin 2) : IsOpenImmersion (wallAffineChart K w e) :=
  wallAffineChart_isOpenImmersion K w e

local instance wallChernLaurentImmersion : IsOpenImmersion (wallLaurentCurveMap K w) := by
  letI := wallLaurentLeft_isOpenImmersion K
  unfold wallLaurentCurveMap
  infer_instance

local instance wallChernProjectionImmersion (e : Fin 2) : IsOpenImmersion (wallLaurentProjection K e) := by
  letI : IsOpenImmersion (wallLaurentProjection K e ≫ wallAffineChart K 0 e) :=
    (wallLaurentProjection_comp_affineChart K 0 e).symm ▸ inferInstanceAs (IsOpenImmersion (wallLaurentCurveMap K 0))
  exact IsOpenImmersion.of_comp (wallLaurentProjection K e) (wallAffineChart K 0 e)

private abbrev U := wallAffineCechOpen K w
private abbrev f := wallStructureMap K w
private abbrev pair := ({0, 1} : Finset (Fin 2))
private abbrev W := pair.inf (U K (w := w))

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the transition coefficient of the two section frames
on the Laurent overlap gives their geometric change-of-frame unit. -/
theorem wallAffineCechLineFrames_transition (E : WallAffineFrames K M) :
    Units.map (wallLaurentCechEvaluation K w).toMonoidHom
      ((schemeLineFrameTransitions M (U K (w := w)) (wallAffineCechLineFrames K E) K (f K (w := w))).unit 0 1) =
      specStructureModuleIsoUnit ((wallFrameOnLaurent K 1 (E 1)).symm ≪≫ wallFrameOnLaurent K 0 (E 0)) := by
  let a : Γ(wallCurve K w,W K (w := w)) :=
    ((schemeLineFrameTransitions M (U K (w := w)) (wallAffineCechLineFrames K E) K (f K (w := w))).unit 0 1).val
  apply Units.ext
  have h := congrArg (fun d : (LaurentPolynomial K)ˣ => (d : LaurentPolynomial K))
    (wallAffineCechLineFrames_transition_value K E)
  change wallLaurentSectionValue K w a = _ at h
  change wallLaurentCechEvaluation K w a = _
  exact (wallLaurentCechEvaluation_apply K w a).trans
    ((wallLaurentSectionValue_apply K w a).symm.trans h)

/-- The actual geometric wall Chern class has trace equal to the wall degree. -/
theorem wallAffineCotangentChernClass_degree (E : WallAffineFrames K M) :
    wallAffineCotangentCechTrace K w
      (schemeLineFrameChernClass M K (wallStructureMap K w) (wallAffineCechOpen K w)
        (wallAffineCechLineFrames K E)) =
      (wallLineBundleDegree K E : K) := by
  unfold schemeLineFrameChernClass
  rw [wallAffineCotangentCechTrace_unitClass, wallAffineCechLineFrames_transition K E]
  exact wallLineBundle_cotangentTrace_degree K E

/-- The trace in derived cotangent cohomology evaluates the line degree. -/
theorem wallDerivedCotangentChernClass_degree (E : WallAffineFrames K M) :
    wallDerivedCotangentTrace K w (wallAffineCotangentDerivedHOneEquiv K w
      (schemeLineFrameChernClass M K (wallStructureMap K w) (wallAffineCechOpen K w)
        (wallAffineCechLineFrames K E))) =
      (wallLineBundleDegree K E : K) :=
  (wallDerivedCotangentTrace_compare K w _).trans (wallAffineCotangentChernClass_degree K E)

end

end Uniruledness.AbelianCover
