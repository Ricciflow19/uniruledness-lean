import Uniruledness.AbelianCover.ClosedFiniteFiberHOne
import Uniruledness.AbelianCover.NormalizationAnalyticCotangentCohomology
import Uniruledness.AbelianCover.NormalizationComplexFiniteFibers

/-!
# The analytic cotangent direct image on the toric base
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

private abbrev Z := TopCat.of normalizationComplexPoints
private abbrev Y := TopCat.of toricComplexPoints

local instance normalizationAnalyticDirectImageProjectiveHausdorff (J : Type) [Fintype J] :
    T2Space (ℙ ℂ (J → ℂ)) := complexProjectivization_t2Space J

local instance normalizationAnalyticDirectImageHasExt (T : TopCat.{0}) :
    HasExt.{0} (TopCat.Sheaf (ModuleCat ℂ) T) := hasExt_of_enoughInjectives _

/-- The continuous map of ordinary complex points in the normalization
projection. -/
def normalizationComplexProjectionTopCat : Z ⟶ Y :=
  TopCat.ofHom ⟨normalizationComplexProjection, normalizationComplexProjection_continuous⟩

/-- The holomorphic cotangent sheaf of the normalization pushed onto
the ordinary complex toric base. -/
def normalizationAnalyticCotangentDirectImage : TopCat.Sheaf (ModuleCat ℂ) Y :=
  (TopCat.Sheaf.pushforward (ModuleCat ℂ) normalizationComplexProjectionTopCat).obj
    normalizationAnalyticCotangentSheaf

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Computing the first cohomology of the analytic cotangent direct
image gives the first analytic cotangent cohomology of the normalization. -/
def normalizationAnalyticCotangentDirectImageHOneEquiv :
    topologicalModuleHOne normalizationAnalyticCotangentDirectImage ≃ₗ[ℂ]
      normalizationAnalyticCotangentHOne :=
  topologicalModuleHOne_closedFinitePushforwardEquiv (R := ℂ) normalizationComplexProjectionTopCat
    normalizationComplexProjection_isClosedMap normalizationComplexProjection_finite_fiber
    normalizationAnalyticCotangentSheaf

end

end Uniruledness.AbelianCover
