import Uniruledness.AbelianCover.ExplicitToricKummerDegree
import Uniruledness.AbelianCover.ToricKummerCover
import Uniruledness.AppendixA.BoundaryIntersections

/-!
# The simultaneous boundary intersection on the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizedBoundaryIntersectionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 6600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a boundary intersection gives the scheme defined by
the sum of the individually pulled-back ray ideals. -/
theorem hBranchNormalization_boundaryIntersection_ker (A : Finset (Fin 6)) :
    let p := toricKummerCoverMap K (hBranchRatio K)
    let b := boundaryIntersectionInclusion K A
    (pullback.snd b p).ker = ⨆ a : ↥A, (rayBoundaryIdeal K a.val).comap p := by
  let p := toricKummerCoverMap K (hBranchRatio K)
  let b := boundaryIntersectionInclusion K A
  letI : IsClosedImmersion b := boundaryIntersectionInclusion_isClosedImmersion K A
  let H := (IsPullback.of_hasPullback b p).flip
  have h : H.isoPullback.hom ≫ pullback.fst p b = pullback.snd b p := H.isoPullback_hom_fst
  change (pullback.snd b p).ker = _
  rw [← h, Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion]
  change ((boundaryIntersectionIdeal K A).subschemeι.ker).comap p = _
  rw [Scheme.IdealSheafData.ker_subschemeι, boundaryIntersectionIdeal,
    (Scheme.IdealSheafData.map_gc (f := p)).l_iSup]

end

end Uniruledness.AbelianCover
