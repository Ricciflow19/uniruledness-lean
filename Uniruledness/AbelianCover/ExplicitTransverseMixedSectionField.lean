import Uniruledness.AbelianCover.ExplicitTransverseChartRationalRestriction
import Uniruledness.AbelianCover.MixedBranchGenericFractionField
import Uniruledness.AbelianCover.NormalizationCharacterSections

/-!
# The mixed local model and actual normalization sections in the common field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance mixedSectionBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

local instance mixedSectionBaseGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance mixedSectionFieldGround : Algebra K (L K) := normalizationFieldGroundAlgebra K (X K) (L K) (f K)
local instance mixedSectionGroundSMul : SMul K (L K) := (mixedSectionFieldGround K).toSMul
local instance mixedSectionExtensionSMul : SMul (F K) (L K) := (inferInstance : Algebra (F K) (L K)).toSMul
local instance mixedSectionFieldTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := F K) (A := L K)
    (fun r => RingHom.congr_fun (normalizationFieldGroundHom_explicitKummer K) r)

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

variable {i : MaximalChart} (C : ExplicitBranchTransverseChart K i)

/-- The cubic model obtained from the chosen unit denominator. -/
abbrev ExplicitBranchTransverseChart.mixedRing : Type u :=
  CubicRootAlgebra (branchLocalRatio (C.branchSections ∘ C.perm) C.denominator)

/-- The nonempty base open underlying the chosen transverse chart. -/
theorem ExplicitBranchTransverseChart.nonemptyOpen :
    letI := C.chartOpenImmersion
    Nonempty (C.chart ''ᵁ ⊤) := by
  letI := C.chartOpenImmersion
  obtain ⟨x⟩ := C.sourceNonempty
  exact ⟨⟨C.chart x, ⟨x, trivial, rfl⟩⟩⟩

private abbrev U : (X K).Opens :=
  letI := C.chartOpenImmersion
  C.chart ''ᵁ ⊤
private abbrev A := (normalizationSectionsOverBase K (X K) (L K) (f K)).obj (op (U K C))

private instance mixedSectionRingDomain : IsDomain C.ring := by
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  exact Function.Injective.isDomain (C.functionFieldMap K) (affineChartFunctionFieldMap_injective C.chart)

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the mixed local model in the actual normalization
function field, with its actual ground algebra. -/
def ExplicitBranchTransverseChart.mixedFieldAlgHom :
    letI := C.ground
    C.mixedRing K →ₐ[K] L K := by
  letI := C.ground
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI : Algebra C.ring (F K) := (C.functionFieldMap K).toAlgebra
  letI : IsScalarTower K C.ring (F K) :=
    IsScalarTower.of_algebraMap_eq (fun r => (C.functionFieldMap_constant K r).symm)
  letI : IsFractionRing C.ring (F K) := affineChartFunctionFieldMap_isFractionRing C.chart
  exact mixedBranchGenericAlgHom (K := K) C.branchSections C.genericFiber C.perm C.denominator C.denominator_eq

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ExplicitBranchTransverseChart.mixedFieldAlgHom_coeff (r : C.ring) :
    letI := C.ground
    C.mixedFieldAlgHom K (algebraMap C.ring (C.mixedRing K) r) =
      algebraMap (F K) (L K) (C.functionFieldMap K r) := by
  letI := C.ground
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI : Algebra C.ring (F K) := (C.functionFieldMap K).toAlgebra
  letI : IsScalarTower K C.ring (F K) :=
    IsScalarTower.of_algebraMap_eq (fun a => (C.functionFieldMap_constant K a).symm)
  letI : IsFractionRing C.ring (F K) := affineChartFunctionFieldMap_isFractionRing C.chart
  exact mixedBranchGenericAlgHom_coeff (K := K) C.branchSections C.genericFiber C.perm C.denominator
    C.denominator_eq r

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
theorem ExplicitBranchTransverseChart.mixedField_isFractionRing :
    letI := C.ground
    letI := (C.mixedFieldAlgHom K).toRingHom.toAlgebra
    IsFractionRing (C.mixedRing K) (L K) := by
  letI := C.ground
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI : Algebra C.ring (F K) := (C.functionFieldMap K).toAlgebra
  letI : IsScalarTower K C.ring (F K) :=
    IsScalarTower.of_algebraMap_eq (fun a => (C.functionFieldMap_constant K a).symm)
  letI : IsFractionRing C.ring (F K) := affineChartFunctionFieldMap_isFractionRing C.chart
  exact mixedBranchGeneric_isFractionRing (K := K) C.branchSections C.genericFiber C.perm C.denominator
    C.denominator_eq

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual section algebra on the inverse image is the mixed
cubic model, by an isomorphism commuting with rational evaluation. -/
theorem ExplicitBranchTransverseChart.mixedSectionFieldEquiv :
    letI := C.ground
    letI := C.nonemptyOpen K
    ∃ e : A K C ≃ₐ[K] C.mixedRing K,
      (C.mixedFieldAlgHom K).comp e.toAlgHom = normalizationSectionFieldAlgHom K (X K) (L K) (f K) (U K C) := by
  letI := C.ground
  letI := C.chartOpenImmersion
  letI := C.sourceNonempty
  letI := C.nonemptyOpen K
  letI := C.etaleCoordinates
  letI : Algebra C.ring (F K) := (C.functionFieldMap K).toAlgebra
  letI : IsScalarTower K C.ring (F K) :=
    IsScalarTower.of_algebraMap_eq (fun r => (C.functionFieldMap_constant K r).symm)
  letI : IsFractionRing C.ring (F K) := affineChartFunctionFieldMap_isFractionRing C.chart
  let s := C.branchSections
  let P := C.mixedRing K
  letI : IsDomain (BranchAlgebra s) := branchAlgebra_isDomain s C.genericFiber
  letI : IsIntegrallyClosed (BranchAlgebra s) := branchMixedModel_normal K s C.perm C.denominator C.denominator_eq
    C.coordinates C.active C.coordinate_eq C.unit_off_active C.three_isUnit
  obtain ⟨e, he⟩ := branchNormalization_has_characterSpecSectionsEquiv (X K) (L K) C.ring C.chart s C.genericFiber
  let b := branchMixedModelEquiv s C.perm C.denominator C.denominator_eq
  let E : A K C ≃+* P := e.trans b.toRingEquiv
  let q := normalizationSectionFieldAlgHom K (X K) (L K) (f K) (U K C)
  let m := C.mixedFieldAlgHom K
  have h (a : A K C) : m (E a) = q a := by
    change branchAlgebraToField s C.genericFiber (b.symm (b (e a))) = _
    rw [b.symm_apply_apply]
    exact he a
  have hInj : Function.Injective m := mixedBranchGenericAlgHom_injective (K := K) s C.genericFiber
    C.perm C.denominator C.denominator_eq
  let E' : A K C ≃ₐ[K] P :=
    { E with commutes' := fun r => hInj (by
        change m (E (algebraMap K (A K C) r)) = m (algebraMap K P r)
        rw [h, q.commutes, m.commutes]) }
  exact ⟨E', AlgHom.ext h⟩

end

end Uniruledness.AbelianCover
