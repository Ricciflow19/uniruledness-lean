import Uniruledness.AbelianCover.BranchNormalizationChart
import Uniruledness.AbelianCover.FieldNormalizationGenericChart

/-!
# Generic evaluation in the affine character chart of a normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable (X : Scheme.{u}) [IsIntegral X] (L : Type u) [Field L] [Algebra X.functionField L]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine character evaluation in the normalization's extension
field represents the same generic point as the geometric normalization. -/
theorem branchNormalizationChartIso_genericPoint (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U]
    (s : Fin 4 → Γ(X, U)) [IsIntegrallyClosed (BranchAlgebra s)]
    (χ : BranchAlgebra (algebraMap Γ(X, U) X.functionField ∘ s) ≃ₐ[X.functionField] L) :
    Spec.map (CommRingCat.ofHom (branchAlgebraToField s χ)) ≫
      (branchNormalizationChartIso X L U hU s χ).inv ≫
      ((fieldNormalizationMap X L) ⁻¹ᵁ U).ι = extensionToNormalization X L := by
  let A := Γ(X, U)
  let F := X.functionField
  let C := BranchAlgebra s
  letI : IsFractionRing A F := functionField_isFractionRing_of_isAffineOpen X U hU
  letI : Algebra A L := ((algebraMap F L).comp (X.germToFunctionField U).hom).toAlgebra
  letI : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq' rfl
  letI : IsDomain C := branchAlgebra_isDomain s χ
  letI : Algebra C L := (branchAlgebraToField s χ).toAlgebra
  letI : IsFractionRing C L := branchAlgebra_isFractionRing s χ
  letI : Module.Finite A C := branchAlgebra_moduleFinite s
  exact fieldNormalizationAffineChartIso_genericPoint X L U hU C (branchAlgebraToField_isScalarTower s χ)

end

end Uniruledness.AbelianCover
