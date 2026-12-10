import Uniruledness.AbelianCover.NormalizationCanonicalCubeTransitions
import Uniruledness.AbelianCover.NormalizationFaceRationalCoefficient
import Uniruledness.AbelianCover.ToricCoverRationalCanonicalVolume

/-!
# Actual overlap compatibility of the canonical Cartier frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance canonicalOverlapIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance canonicalOverlapFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev A (U : (X K).Opens) := (normalizationSectionsOverBase K (X K) (L K) (f K)).obj (op U)
private abbrev res {U V : (X K).Opens} (h : V ≤ U) :=
  ((normalizationSectionsOverBase K (X K) (L K) (f K)).map (homOfLE h).op).hom

local instance canonicalOverlapGround : Algebra K (L K) := normalizationFieldGroundAlgebra K (X K) (L K) (f K)

variable [FiniteDimensional (F K) (L K)]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen canonical sections agree on a framed overlap after
multiplication by the actual pullback of the base Cartier transition. -/
theorem normalizationCanonicalCube_cartierTransition (s : FanFace) (i j : MaximalChart)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j)
    (U V W : (X K).Opens) [Nonempty U] [Nonempty V] [Nonempty W]
    (hU : W ≤ U) (hV : W ≤ V) (hS : W ≤ toricFaceInclusion K s ''ᵁ ⊤) (hW : IsAffineOpen W)
    (b : Module.Basis (Fin 3) (A K W) Ω[A K W⁄K])
    (x : RelativeCanonicalCube K (A K U) 3) (y : RelativeCanonicalCube K (A K V) 3)
    (hx : normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 U x = toricCoverCanonicalCubeFrame K i)
    (hy : normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 V y = toricCoverCanonicalCubeFrame K j) :
    let c : A K W := normalizationFaceCoefficient K (L K) s W hS
      (divisorTransition K canonicalCubeBaseDivisor hi hj)
    canonicalCubeOfAlgHom 3 (res K hV) y = c • canonicalCubeOfAlgHom 3 (res K hU) x := by
  let u := divisorTransition K canonicalCubeBaseDivisor hi hj
  let c : A K W := normalizationFaceCoefficient K (L K) s W hS u
  change canonicalCubeOfAlgHom 3 (res K hV) y = c • canonicalCubeOfAlgHom 3 (res K hU) x
  apply normalizationCanonicalCube_transition_of_rational K (X K) (L K) (f K) U V W hU hV hW b x y c
  rw [hx, hy, toricCoverCanonicalCubeFrame_transition K s i j hi hj]
  exact congrArg (fun r : L K => r • toricCoverCanonicalCubeFrame K i)
    (normalizationFaceCoefficient_toField K (L K) s W hS u).symm

end

end Uniruledness.AbelianCover
