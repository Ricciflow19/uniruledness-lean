import Uniruledness.AbelianCover.AffineCoverCotangentCechDerivedHOne
import Uniruledness.AbelianCover.BranchLogCechGlobalVanishing
import Uniruledness.AbelianCover.ExplicitComplexKummerCover
import Uniruledness.AbelianCover.NormalizationCharacterLogCechComparison
import Uniruledness.AbelianCover.NormalizationCotangentCechDimensionReduction
import Uniruledness.AbelianCover.SchemeModuleCechGlobalSections

/-!
# The normalization has no global algebraic one-forms
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance globalSectionsBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private abbrev n := toricKummerCoverMap K (hBranchRatio K)
private abbrev p := n K ≫ toricStructureMap K
private abbrev U := toricCechChartOpen K
private abbrev V (i : MaximalChart) := n K ⁻¹ᵁ U K i
private abbrev Q := schemeRelativeCotangentSheaf K (p K)

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Cotangent sections of the normalization preimages that agree on
overlaps vanish in each character. -/
theorem normalizationCotangentCechZero_eq_zero {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (x : ModulePresheafCechZero (normalizationCotangentPresheafOnBase K) (U K))
    (hx : modulePresheafCechDifferentialZero (normalizationCotangentPresheafOnBase K) (U K) x = 0) :
    x = 0 := by
  let E := (modulePresheafCechFamilyHZeroOneEquiv (normalizationCotangentPresheafOnBase K)
    (normalizationCotangentCharacterPresheaf K hξ) (normalizationCotangentCharacterInclusion K hξ)
    (U K) (fun _ => normalizationCotangentCharacterAssembly_bijective K hξ _)).1
  let y : (modulePresheafCechDifferentialZero (normalizationCotangentPresheafOnBase K) (U K)).ker :=
    ⟨x, hx⟩
  have h : E y = 0 := by
    funext a
    let F := (normalizationCharacterLogCechHZeroOneOfRanges K hξ a
      (normalizationCharacterCechLog_range_eq K hξ a)).1
    have hz : F (E y a) = 0 := by
      apply Subtype.ext
      exact branchCharacterLogCechZero_eq_zero K a (F (E y a)).val (F (E y a)).property
    change E y a = 0
    exact F.injective (hz.trans (map_zero F).symm)
  exact congrArg Subtype.val (E.injective (h.trans (map_zero E).symm))

set_option maxHeartbeats 9800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The global sections of the actual relative cotangent sheaf of the
normalized cover are zero. -/
theorem normalizationCotangentGlobalSection_eq_zero {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (s : (schemeModuleGroundPresheaf K (p K) (Q K)).obj (op ⊤)) : s = 0 := by
  have hCover : iSup (V K) = ⊤ := by
    apply top_unique
    intro z _
    have hz : n K z ∈ iSup (U K) := by rw [toricCechChartOpen_iSup K]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hz
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  have hAff (J : Finset MaximalChart) (hJ : J.Nonempty) : IsAffineOpen (J.inf (V K)) := by
    rw [← schemePreimage_cechInf (n K) (U K) J]
    exact (toricCechIntersection_isAffine K J hJ).preimage (n K)
  let P := schemeCotangentPresheaf K (p K)
  let D := (TopologicalSpace.Opens.map (n K).base).op ⋙ P
  let E := schemeModuleCechGlobalSectionsEquiv K (p K) (Q K) (V K) hCover
  let F := (modulePresheafCechHZeroOneEquivOfSectionwiseBijective
    (schemeRelativeCotangentToSheafSections K (p K)) (V K)
    (fun J hJ => schemeRelativeCotangentToSheafSections_affine_bijective K (p K) (hAff J hJ))).1
  let G := cechKernelEquivOfChain
    (modulePresheafCechDifferentialZero D (U K)) (modulePresheafCechDifferentialZero P (V K))
    (cechPreimageEquivZero (n K) P (U K)) (cechPreimageEquivOne (n K) P (U K))
    (cechPreimageEquiv_comm_zero (n K) P (U K))
  let H := E.trans (F.symm.trans G.symm)
  have h : H s = 0 := by
    apply Subtype.ext
    exact normalizationCotangentCechZero_eq_zero K hξ (H s).val (H s).property
  exact H.injective (h.trans (map_zero H).symm)

/-- In particular, the complex threefold has zero global algebraic
cotangent sections. -/
theorem hBranchComplexCotangentGlobalSection_eq_zero
    (s : (schemeModuleGroundPresheaf ℂ (p ℂ) (Q ℂ)).obj (op ⊤)) : s = 0 := by
  letI := hBranchToricFunctionField_charZero ℂ
  exact normalizationCotangentGlobalSection_eq_zero ℂ (Complex.isPrimitiveRoot_exp 3 (by decide)) s

end

end Uniruledness.AbelianCover
