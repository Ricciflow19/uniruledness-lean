import Uniruledness.AbelianCover.ExplicitBranchLogCotangentLocalization
import Uniruledness.AbelianCover.ToricCechComplexInFrames

/-!
# A common function-field frame for toric Cartier twists
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance toricCartierFieldIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev torusFace : FanFace := ⟨∅, ⟨0, Finset.empty_subset _⟩⟩

private theorem imageTransition_toTorus (d : InvariantDivisor) (s : FanFace) (i j : MaximalChart)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) :
    Units.map (branchLogFaceFieldMap K s).toMonoidHom (divisorTransition K d hi hj) =
      Units.map (branchLogFaceFieldMap K torusFace).toMonoidHom
        (divisorTransition K d (Finset.empty_subset (chartFacets i)) (Finset.empty_subset (chartFacets j))) := by
  let h : torusFace.val ⊆ s.val := Finset.empty_subset _
  apply Units.ext
  change branchLogFaceFieldMap K s (divisorTransition K d hi hj) =
    branchLogFaceFieldMap K torusFace (divisorTransition K d (h.trans hi) (h.trans hj))
  have he := RingHom.congr_fun (affineFaceFunctionFieldMap_restriction K torusFace s h)
    (divisorTransition K d hi hj : ChartRing K s.val)
  have ht := congrArg Units.val (divisorTransition_restrict K d h hi hj)
  exact he.symm.trans (congrArg (branchLogFaceFieldMap K torusFace) ht)

/-- The unit taking a local Cartier frame to the common frame of
chart zero on the dense torus. -/
def toricFunctionFieldCartierFrame (d : InvariantDivisor) (i : MaximalChart) :
    ((toricScheme K).functionField)ˣ :=
  Units.map (branchLogFaceFieldMap K torusFace).toMonoidHom
    (divisorTransition K d (Finset.empty_subset (chartFacets 0)) (Finset.empty_subset (chartFacets i)))

/-- Twisting by the common function-field frame absorbs the local
Cartier transition on any common affine face. -/
theorem toricFunctionFieldCartierFrame_transition (d : InvariantDivisor) (s : FanFace)
    (i j : MaximalChart) (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) :
    toricFunctionFieldCartierFrame K d i *
      Units.map (branchLogFaceFieldMap K s).toMonoidHom (divisorTransition K d hi hj) =
        toricFunctionFieldCartierFrame K d j := by
  rw [imageTransition_toTorus K d s i j hi hj]
  unfold toricFunctionFieldCartierFrame
  rw [← map_mul, divisorTransition_cocycle]

end

end Uniruledness.AbelianCover
