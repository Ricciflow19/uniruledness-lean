import Uniruledness.AbelianCover.AffineCoverCotangentCechDerivedHOne
import Uniruledness.AbelianCover.NormalizationCotangentCechLogComparison

/-!
# Algebraic degree-one cohomology of the normalization's cotangent sheaf
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian TopologicalSpace Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance normalizationDerivedBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance normalizationDerivedHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

variable [CharZero (toricScheme K).functionField]

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev n := toricKummerCoverMap K (hBranchRatio K)
private abbrev p := n K ≫ toricStructureMap K
private abbrev Q := schemeRelativeCotangentSheaf K (p K)

set_option maxHeartbeats 7800000 in
set_option backward.isDefEq.respectTransparency false in
/-- On the affine preimage cover of the degree-27 normalization,
cotangent Čech cohomology agrees with algebraic sheaf cohomology. -/
def normalizationCotangentDerivedHOneEquiv :
    letI := schemeModuleGroundLinear K (p K)
    NormalizationPreimageCotangentCechHOne K ≃ₗ[K] moduleHOne (Q K) := by
  let U := toricCechChartOpen K
  let V (i : MaximalChart) := n K ⁻¹ᵁ U i
  have hCover : iSup V = ⊤ := by
    apply top_unique
    intro z _
    have hz : n K z ∈ iSup U := by rw [toricCechChartOpen_iSup K]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  have hAff (J : Finset MaximalChart) (hJ : J.Nonempty) : IsAffineOpen (J.inf V) := by
    rw [← schemePreimage_cechInf (n K) U J]
    exact (toricCechIntersection_isAffine K J hJ).preimage (n K)
  exact affineCoverCotangentCechDerivedHOneEquiv K (p K) V hAff hCover

/-- The first algebraic cohomology of the relative cotangent sheaf
of the explicit normalization has dimension 29. -/
theorem normalizationCotangentDerivedHOne_finrank {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :
    letI := schemeModuleGroundLinear K (p K)
    Module.finrank K (moduleHOne (Q K)) = 29 :=
  (normalizationCotangentDerivedHOneEquiv K).finrank_eq.symm.trans
    (normalizationPreimageCotangentCechHOne_finrank K hξ)

end

end Uniruledness.AbelianCover
