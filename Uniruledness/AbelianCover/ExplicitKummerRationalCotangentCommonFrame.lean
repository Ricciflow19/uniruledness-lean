import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentFrameChange
import Uniruledness.AbelianCover.ToricFunctionFieldCartierFrames

/-!
# The common rational image of a character's logarithmic forms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance commonEigenframeBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance commonEigenframeGroundAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The common rational frame agrees with the transition from chart zero. -/
theorem toricFunctionFieldCartierFrame_eq_transition (d : InvariantDivisor) (i : MaximalChart) :
    toricFunctionFieldCartierFrame K d i = toricFunctionFieldTransition K (divisorUnitCocycle K d) 0 i := by
  have h₀ : toricFunctionFieldCartierFrame K d 0 = 1 := by
    unfold toricFunctionFieldCartierFrame
    rw [divisorTransition_self, map_one]
  have h := toricFunctionFieldCartierFrame_transition K d (overlapFace 0 i) 0 i
    Finset.inter_subset_left Finset.inter_subset_right
  rw [h₀, one_mul] at h
  exact h.symm

variable [CharZero (F K)]

/-- Pull a common-frame rational differential up to the cover and
multiply it by the character function in chart zero. -/
def hBranchCommonCharacterCotangentMap {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (a : CoverCharacter) :
    Ω[F K⁄K] →ₗ[K] Ω[L K⁄K] :=
  hBranchGenericCharacterFunction K 0 hζ a • (KaehlerDifferential.map K K (F K) (L K)).restrictScalars K

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational image computed in any chart equals the common-frame
image. This is the restriction identity for the character comparison. -/
theorem hBranchCommonCharacterCotangentMap_frame {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (a : CoverCharacter) (i : MaximalChart) (x : Ω[F K⁄K]) :
    hBranchCommonCharacterCotangentMap K hζ a
      ((toricFunctionFieldCartierFrame K (branchCharacterDivisor a) i : F K) • x) =
        hBranchGenericCharacterFunction K i hζ a • KaehlerDifferential.map K K (F K) (L K) x := by
  change hBranchGenericCharacterFunction K 0 hζ a • KaehlerDifferential.map K K (F K) (L K)
    ((toricFunctionFieldCartierFrame K (branchCharacterDivisor a) i : F K) • x) = _
  rw [toricFunctionFieldCartierFrame_eq_transition]
  exact (hBranchGenericCotangent_reframe K a 0 i hζ x).symm

end

end Uniruledness.AbelianCover
