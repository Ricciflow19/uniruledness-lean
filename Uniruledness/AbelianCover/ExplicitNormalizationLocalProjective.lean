import Uniruledness.AbelianCover.ExplicitToricKummerSmooth
import Uniruledness.AbelianCover.NormalizationCharacterSpecChart
import Uniruledness.AbelianCover.NormalizationChartProjectiveEmbedding

/-!
# Local relative projective models of the actual covering threefold
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance localProjectiveBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each base point has an affine neighborhood over which the constructed
normalization is a closed subscheme of projective three-space. -/
theorem hBranchNormalization_has_localProjectiveEmbedding {ζ : (toricScheme K).functionField}
    (hζ : IsPrimitiveRoot ζ 3) (x : toricScheme K) :
    let n := toricKummerCoverMap K (hBranchRatio K)
    ∃ (A : CommRingCat.{u}) (f : Spec A ⟶ toricScheme K) (hf : IsOpenImmersion f)
      (U : (toricScheme K).Opens) (_ : x ∈ U),
      letI := hf
      U = f.opensRange ∧ ∃ j : (n ⁻¹ᵁ U).toScheme ⟶ branchProjectiveSpace A,
        IsClosedImmersion j ∧ j ≫ branchProjectiveStructureMap A ≫ f = (n ∣_ U) ≫ U.ι := by
  obtain ⟨i, p, rfl⟩ := hBranchPolynomialCharts_cover K x
  obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood K i p hζ
  letI := C.ground
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI := C.etaleCoordinates
  let X := toricScheme K
  let L := KummerField (hBranchRatio K)
  let U := C.chart ''ᵁ ⊤
  let s := C.branchSections
  let f := (affineChartFunctionFieldMap C.chart).hom
  let g := C.genericFiber.toRingHom.comp (branchAlgebraMap f s)
  have hg : Function.Injective g := C.genericFiber.injective.comp
    (branchAlgebraMap_injective f s (affineChartFunctionFieldMap_injective C.chart))
  letI : IsDomain (BranchAlgebra s) := Function.Injective.isDomain g hg
  letI : IsIntegrallyClosed (BranchAlgebra s) := branchMixedModel_normal K s
    C.perm C.denominator C.denominator_eq C.coordinates C.active C.coordinate_eq
    C.unit_off_active C.three_isUnit
  obtain ⟨e, he⟩ := branchNormalization_has_characterSpecChart X L C.ring C.chart s C.genericFiber
  have hu : IsUnit (s (C.perm 3)) := by
    change IsUnit (C.branchSections (C.perm 3))
    rw [C.denominator_eq]
    exact C.denominator.isUnit
  obtain ⟨j, hJ, hj⟩ := branchAlgebra_has_projectiveEmbedding_of_isUnit s (C.perm 3) hu
  letI : IsClosedImmersion j := hJ
  refine ⟨C.ring, C.chart, C.chartOpenImmersion, U, hC, C.chart.image_top_eq_opensRange,
    e.hom ≫ j, inferInstance, ?_⟩
  rw [Category.assoc, ← Category.assoc j, hj]
  exact he

end

end Uniruledness.AbelianCover
