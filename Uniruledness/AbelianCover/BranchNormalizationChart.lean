import Uniruledness.AbelianCover.BranchAlgebraFractionField
import Uniruledness.AbelianCover.BranchCubicQuotient
import Uniruledness.AbelianCover.FieldNormalizationFinite

/-!
# Affine character charts for the relative normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option backward.isDefEq.respectTransparency false in
/-- On a nonempty affine chart, a normal character algebra with the specified generic
fiber is the coordinate algebra of the relative normalization. -/
noncomputable def branchNormalizationChartIso (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Fin 4 → Γ(X, U)) [IsIntegrallyClosed (BranchAlgebra s)]
    (e : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L) :
    ((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of (BranchAlgebra s)) := by
  let A := Γ(X, U)
  let F := X.functionField
  let C := BranchAlgebra s
  let _ : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : Algebra A L := ((algebraMap F L).comp (X.germToFunctionField U).hom).toAlgebra
  let _ : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsDomain C := branchAlgebra_isDomain s e
  let _ : Algebra C L := (branchAlgebraToField s e).toAlgebra
  let _ : IsFractionRing C L := branchAlgebra_isFractionRing s e
  let _ : Module.Finite A C := branchAlgebra_moduleFinite s
  exact fieldNormalizationAffineChartIso X L U hU C (branchAlgebraToField_isScalarTower s e)

set_option backward.isDefEq.respectTransparency false in
/-- The character chart has the expected projection to the base open. -/
theorem branchNormalizationChartIso_comp (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Fin 4 → Γ(X, U)) [IsIntegrallyClosed (BranchAlgebra s)]
    (e : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L) :
    (branchNormalizationChartIso X L U hU s e).hom ≫
        Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) (BranchAlgebra s))) =
      (fieldNormalizationMap X L ∣_ U) ≫ hU.isoSpec.hom := by
  let A := Γ(X, U)
  let F := X.functionField
  let C := BranchAlgebra s
  let _ : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  let _ : Algebra A L := ((algebraMap F L).comp (X.germToFunctionField U).hom).toAlgebra
  let _ : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  let _ : IsDomain C := branchAlgebra_isDomain s e
  let _ : Algebra C L := (branchAlgebraToField s e).toAlgebra
  let _ : IsFractionRing C L := branchAlgebra_isFractionRing s e
  let _ : Module.Finite A C := branchAlgebra_moduleFinite s
  exact fieldNormalizationAffineChartIso_comp X L U hU C (branchAlgebraToField_isScalarTower s e)

/-- Where the fourth branch section is a unit, the same normalization chart is cut out
by the three cubic ratio equations. -/
noncomputable def branchNormalizationCubicChartIso (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Fin 4 → Γ(X, U)) [IsIntegrallyClosed (BranchAlgebra s)]
    (e : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L)
    (v : Γ(X, U)ˣ) (hv : s 3 = ↑v) :
    ((fieldNormalizationMap X L) ⁻¹ᵁ U).toScheme ≅ Spec (CommRingCat.of (BranchCubicQuotient s)) :=
  branchNormalizationChartIso X L U hU s e ≪≫
    Scheme.Spec.mapIso (branchCubicQuotientEquiv s v hv).toRingEquiv.toCommRingCatIso.op

end Uniruledness.AbelianCover
