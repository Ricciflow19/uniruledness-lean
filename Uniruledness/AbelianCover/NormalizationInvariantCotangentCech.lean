import Uniruledness.AbelianCover.CotangentCechEquivOfSectionwiseBijective
import Uniruledness.AbelianCover.NormalizationCotangentCechLogComparison
import Uniruledness.AbelianCover.NormalizationInvariantCotangentFaces

/-!
# The invariant cotangent Čech summand is pulled back from the base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance invariantCechBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Actual pullback of base differentials induces the isomorphism
onto the invariant summand of the normalization's cotangent Čech group. -/
def normalizationInvariantCotangentCechPullbackEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    ModulePresheafCechHOne (schemeCotangentPresheaf K (toricStructureMap K)) (toricCechChartOpen K) ≃ₗ[K]
      ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ 0) (toricCechChartOpen K) := by
  apply modulePresheafCechHOneEquivOfSectionwiseBijective (normalizationInvariantCotangentPullback K hξ)
  intro J hJ
  obtain ⟨i, hi⟩ := hJ
  rw [← cechFaceOpen_eq K J ⟨i, hi⟩]
  exact normalizationInvariantCotangentPullback_face_bijective K hξ i _ (fun _ hr => mem_cechCommonRays.mp hr i hi)

/-- The pulled-back invariant summand has dimension three. -/
theorem toricBaseCotangentCechHOne_finrank {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    Module.finrank K
      (ModulePresheafCechHOne (schemeCotangentPresheaf K (toricStructureMap K)) (toricCechChartOpen K)) = 3 := by
  let E := (normalizationInvariantCotangentCechPullbackEquiv K hξ).trans (normalizationCharacterLogCechHOneEquiv K hξ 0)
  exact E.finrank_eq.trans (by simpa only [if_pos rfl, ite_true] using branchCharacterLogCechHOne_finrank K 0)

end

end Uniruledness.AbelianCover
