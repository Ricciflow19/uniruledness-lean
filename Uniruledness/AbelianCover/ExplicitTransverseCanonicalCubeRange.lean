import Uniruledness.AbelianCover.CanonicalCubeRationalRange
import Uniruledness.AbelianCover.ExplicitTransverseMixedSectionField
import Uniruledness.AbelianCover.MixedCanonicalFractionLattice

/-!
# The actual canonical lattice on an explicit transverse normalization chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module Opposite Uniruledness.AppendixA
open scoped BigOperators TensorProduct

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance transverseCanonicalBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

local instance transverseCanonicalBaseGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance transverseCanonicalGround : Algebra K (L K) := normalizationFieldGroundAlgebra K (X K) (L K) (f K)
local instance transverseCanonicalTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq (fun r => RingHom.congr_fun (normalizationFieldGroundHom_explicitKummer K) r)

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private abbrev W := ⋀[L K]^3 Ω[L K⁄K]
private abbrev V := RelativeCanonicalCube K (L K) 3

private def cube (w : W K) : V K := w ⊗ₜ[L K] (w ⊗ₜ[L K] w)

/-- The cubed regular base wedge divided by the squared product of
the four original branch equations in the fixed function field. -/
def toricBranchCorrectedVolume (i : MaximalChart) : V K :=
  let w := exteriorPower.ιMulti (L K) 3 (fun j =>
    KaehlerDifferential.map K K (F K) (L K) (toricRationalRegularBasis K i j))
  let d := (∏ j : Fin 4, algebraMap (F K) (L K) (hBranchFunctionFieldValue K i j)) ^ 2
  d⁻¹ • cube K w

set_option maxRecDepth 2048 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational image of the actual affine canonical cube is generated
by the branch-corrected toric volume over its regular section ring. -/
theorem ExplicitBranchTransverseChart.canonicalCubeRange {i : MaximalChart}
    (C : ExplicitBranchTransverseChart K i) :
    letI := C.chartOpenImmersion
    let U := C.chart ''ᵁ ⊤
    letI := C.ground
    letI := C.nonemptyOpen K
    Set.range (normalizationCanonicalCubeRationalMap K (X K) (L K) (f K) 3 U) =
      Set.range (fun a : C.mixedRing K => C.mixedFieldAlgHom K a • toricBranchCorrectedVolume K i) := by
  letI := C.chartOpenImmersion
  let U := C.chart ''ᵁ ⊤
  letI := C.ground
  letI := C.nonemptyOpen K
  letI := C.etaleCoordinates
  let A := C.ring
  let s := C.branchSections
  let P := C.mixedRing K
  let m := C.mixedFieldAlgHom K
  letI : Algebra A (F K) := (C.functionFieldMap K).toAlgebra
  letI : Algebra A (L K) := ((algebraMap (F K) (L K)).comp (C.functionFieldMap K)).toAlgebra
  letI : Algebra P (L K) := m.toRingHom.toAlgebra
  letI : IsScalarTower K A (F K) :=
    IsScalarTower.of_algebraMap_eq (fun r => (C.functionFieldMap_constant K r).symm)
  letI : IsScalarTower A (F K) (L K) := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsScalarTower K A (L K) := IsScalarTower.of_algebraMap_eq (fun k => by
    change algebraMap K (L K) k = algebraMap (F K) (L K) (C.functionFieldMap K (algebraMap K A k))
    rw [C.functionFieldMap_constant, IsScalarTower.algebraMap_apply K (F K) (L K)])
  letI : IsScalarTower K P (L K) := IsScalarTower.of_algebraMap_eq (fun k => (m.commutes k).symm)
  letI : IsScalarTower A P (L K) := IsScalarTower.of_algebraMap_eq (fun a => (C.mixedFieldAlgHom_coeff K a).symm)
  letI : IsFractionRing P (L K) := C.mixedField_isFractionRing K
  letI : IsDomain P := Function.Injective.isDomain m.toRingHom (IsFractionRing.injective P (L K))
  letI : Module P (V K) := Module.compHom (V K) (algebraMap P (L K))
  have hs (j : Fin 4) : algebraMap P (L K) (algebraMap A P (s j)) =
      algebraMap (F K) (L K) (hBranchFunctionFieldValue K i j) := by
    change m (algebraMap A P (s j)) = _
    rw [C.mixedFieldAlgHom_coeff, C.functionFieldMap_branch]
  have hs₀ (j : Fin 4) : algebraMap A P (s j) ≠ 0 := by
    intro hz
    have h := hs j
    rw [hz, map_zero] at h
    exact (hBranchFunctionFieldValue_ne_zero K i j) ((algebraMap (F K) (L K)).injective (h.symm.trans (map_zero _).symm))
  let b := C.cotangentFrame
  let p := KaehlerDifferential.mapBaseChange K A P
  have hb (j : Fin 3) : KaehlerDifferential.map K K P (L K) (p ((b.baseChange P) j)) =
      KaehlerDifferential.map K K (F K) (L K) (toricRationalRegularBasis K i j) := by
    rw [Basis.baseChange_apply, mapBaseChange_tmul, one_smul, kaehlerDifferential_map_tower,
      ← kaehlerDifferential_map_tower K A (F K) (L K), C.cotangentFrame_rational]
  obtain ⟨c, hc⟩ := mixedCanonicalFractionLattice_eq K A s C.perm C.denominator (L K)
    C.denominator_eq C.coordinates C.active C.coordinate_eq C.unit_off_active C.three_isUnit b hs₀
  let w := exteriorPower.ιMulti (L K) 3 (fractionCotangentBasis K P (L K) c)
  have hSpan : Submodule.span P ({cube K w} : Set (V K)) =
      Submodule.span P {toricBranchCorrectedVolume K i} := by
    dsimp only at hc
    simpa only [hb, map_pow, map_prod, hs, toricBranchCorrectedVolume, cube, w] using hc
  have hm : m = IsScalarTower.toAlgHom K P (L K) := AlgHom.ext fun _ => rfl
  have hw : cotangentOfAlgHom m ∘ c = fractionCotangentBasis K P (L K) c := by
    funext j
    rw [Function.comp_apply, hm, cotangentOfAlgebraMap_apply, fractionCotangentBasis_apply]
  have hRange (y : V K) : Set.range (fun a : P => m a • y) =
      (Submodule.span P {y} : Set (V K)) := by
    ext z
    exact Submodule.mem_span_singleton.symm
  obtain ⟨e, he⟩ := C.mixedSectionFieldEquiv K
  change Set.range (canonicalCubeOfAlgHom 3 (normalizationSectionFieldAlgHom K (X K) (L K) (f K) U)) = _
  rw [← he, canonicalCubeOfAlgHom_range_comp_equiv, canonicalCubeOfAlgHom_range_of_basis c, hw]
  change Set.range (fun a : P => m a • cube K w) = Set.range (fun a : P => m a • toricBranchCorrectedVolume K i)
  rw [hRange, hRange, hSpan]

end

end Uniruledness.AbelianCover
