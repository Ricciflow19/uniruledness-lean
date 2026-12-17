import Uniruledness.AbelianCover.BranchAlgebraGround
import Uniruledness.AbelianCover.CotangentBasisAlgebraEquiv
import Uniruledness.AbelianCover.ExplicitToricKummerSmooth
import Uniruledness.AbelianCover.MixedChartCanonicalBaseBasis
import Uniruledness.AbelianCover.NormalizationCharacterSpecChart
import Uniruledness.AbelianCover.SchemeAffineChartSectionAlgebra

/-!
# Actual differential frames on the transverse normalization cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance explicitCotangentFrameBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private abbrev Z := toricKummerCover K (hBranchRatio K)
private abbrev p := toricKummerCoverMap K (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev g := p K ≫ f K
private abbrev A (U : (toricScheme K).Opens) := (schemeSectionsOver K (g K)).obj (op (p K ⁻¹ᵁ U))

set_option maxRecDepth 2048 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over the image of a transverse chart, the actual section module
of ordinary differentials on the normalization has a basis of rank three. -/
theorem ExplicitBranchTransverseChart.normalizationCotangentBasis
    {i : MaximalChart} (C : ExplicitBranchTransverseChart K i) :
    letI := C.chartOpenImmersion
    Nonempty (Module.Basis (Fin 3) (A K (C.chart ''ᵁ ⊤)) Ω[A K (C.chart ''ᵁ ⊤)⁄K]) := by
  let I := KummerField (hBranchRatio K)
  letI : IsIntegral (Z K) := toricKummerCover_isIntegral K (hBranchRatio K)
  letI := C.ground
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI := C.etaleCoordinates
  let R := C.ring
  let F := (toricScheme K).functionField
  letI : Algebra R F := (affineChartFunctionFieldMap C.chart).hom.toAlgebra
  letI : IsDomain R := Function.Injective.isDomain (affineChartFunctionFieldMap C.chart).hom
    (affineChartFunctionFieldMap_injective C.chart)
  letI : IsFractionRing R F := affineChartFunctionFieldMap_isFractionRing C.chart
  let s := C.branchSections
  let B := BranchAlgebra s
  let P := CubicRootAlgebra (branchLocalRatio (s ∘ C.perm) C.denominator)
  let U := C.chart ''ᵁ ⊤
  let V := p K ⁻¹ᵁ U
  let e := branchMixedModelEquiv s C.perm C.denominator C.denominator_eq
  letI : IsDomain B := branchAlgebra_isDomain s C.genericFiber
  letI : IsDomain P := Function.Injective.isDomain e.symm.toRingHom e.symm.injective
  letI : IsIntegrallyClosed B := branchMixedModel_normal K s C.perm C.denominator C.denominator_eq
    C.coordinates C.active C.coordinate_eq C.unit_off_active C.three_isUnit
  obtain ⟨j, hj⟩ := branchNormalization_has_characterSpecChart (toricScheme K) I R C.chart s C.genericFiber
  let q := j.inv ≫ V.ι
  letI : IsOpenImmersion q := inferInstanceAs (IsOpenImmersion (j.inv ≫ V.ι))
  let v := Spec.map (CommRingCat.ofHom (algebraMap R B))
  have hj' : j.hom ≫ v ≫ C.chart = (p K ∣_ U) ≫ U.ι := hj
  have hR : (p K ∣_ U) ≫ U.ι = V.ι ≫ p K := by rw [morphismRestrict_ι]
  have hG : j.hom ≫ v ≫ C.chart ≫ f K = V.ι ≫ p K ≫ f K := by
    simpa only [Category.assoc] using congrArg (fun h => h ≫ f K) (hj'.trans hR)
  have hq : q ≫ g K = Spec.map (CommRingCat.ofHom (algebraMap K B)) := by
    change (j.inv ≫ V.ι) ≫ p K ≫ f K = _
    rw [Category.assoc, ← hG, j.inv_hom_id_assoc, C.overGround, ← Spec.map_comp]
    rfl
  have hV : q ''ᵁ ⊤ = V := by
    rw [q.image_top_eq_opensRange]
    change (j.inv ≫ V.ι).opensRange = V
    rw [Scheme.Hom.opensRange_comp_of_isIso, V.opensRange_ι]
  let E : B ≃ₐ[K] A K U :=
    Eq.rec (motive := fun W _ => B ≃ₐ[K] (schemeSectionsOver K (g K)).obj (op W))
      (schemeAffineChartSectionAlgEquiv K (g K) (CommRingCat.of B) q hq) hV
  obtain ⟨c, _⟩ := mixedChartCotangent_cubed_determinant_in_base_basis K R s C.perm C.denominator
    C.denominator_eq C.coordinates C.active C.coordinate_eq C.unit_off_active C.three_isUnit
    C.cotangentFrame
  exact ⟨cotangentBasisOfAlgEquiv ((e.symm.restrictScalars K).trans E) c⟩

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of the base has an affine neighbourhood whose
normalization preimage has actual cotangent sections free of rank three. -/
theorem hBranchNormalization_affineCotangentBasis_cover (x : toricScheme K)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ U : (toricScheme K).Opens, x ∈ U ∧ IsAffineOpen U ∧
      Nonempty (Module.Basis (Fin 3) (A K U) Ω[A K U⁄K]) := by
  obtain ⟨i, y, hy⟩ := hBranchPolynomialCharts_cover K x
  obtain ⟨C, hC⟩ := hBranchNormalization_transverse_neighbourhood K i y hζ
  letI := C.chartOpenImmersion
  let U := C.chart ''ᵁ ⊤
  have hAff : IsAffineOpen U := by
    change IsAffineOpen (C.chart ''ᵁ ⊤)
    rw [C.chart.image_top_eq_opensRange]
    exact isAffineOpen_opensRange C.chart
  exact ⟨U, hy ▸ hC, hAff, ExplicitBranchTransverseChart.normalizationCotangentBasis K C⟩

end

end Uniruledness.AbelianCover
