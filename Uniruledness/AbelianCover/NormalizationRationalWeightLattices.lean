import Uniruledness.AbelianCover.NormalizationFieldGroundComparison
import Uniruledness.AbelianCover.RationalCotangentEigenFieldScalars
import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentCharacters

/-!
# Rational character spaces of the actual normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance rationalWeightIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance rationalWeightBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance rationalWeightCoverAlgebra : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (toricStructureMap K)

local instance (priority := 10000) rationalWeightGroundSMul : SMul K (L K) :=
  (rationalWeightCoverAlgebra K).toSMul

local instance (priority := 10000) rationalWeightFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance rationalWeightCoverTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

private abbrev rationalDeckCoords {ξ : K} (hξ : IsPrimitiveRoot ξ 3) :=
  hBranchKummerGaloisEquiv K (hξ.map_of_injective (hBranchGroundFieldMap K).injective)

private abbrev rationalCharacterWeight {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (σ : Gal(L K/F K)) :=
  algebraMap K (L K) (ξ ^ (∑ j : Fin 3, a j * rationalDeckCoords K hξ (.ofMul σ) j).val)

/-- The rational differential eigenspace is a module over the base
function field and therefore over every affine face ring. -/
def normalizationRationalWeightLattice {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :
    Submodule (F K) Ω[L K⁄K] := by
  letI : IsGalois (F K) (L K) := ⟨⟩
  exact rationalCotangentFieldEigenSubmodule (K := K) (rationalCharacterWeight K hξ a)

set_option maxHeartbeats 5600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Membership can be tested using the same explicit deck coordinates as
on the character presheaf of the actual cover. -/
theorem normalizationRationalWeightLattice_mem_iff {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (x : Ω[L K⁄K]) :
    x ∈ normalizationRationalWeightLattice K hξ a ↔
      ∀ g : CoverCharacter,
        cotangentOfAlgHom (((rationalDeckCoords K hξ).symm g).toMul.restrictScalars K).toAlgHom x =
          ξ ^ (∑ j : Fin 3, a j * g j).val • x := by
  let J := rationalDeckCoords K hξ
  change (∀ σ : Gal(L K/F K), cotangentOfAlgHom (σ.restrictScalars K).toAlgHom x =
    algebraMap K (L K) (ξ ^ (∑ j : Fin 3, a j * J (.ofMul σ) j).val) • x) ↔ _
  constructor
  · intro h g
    have hUse := h (J.symm g).toMul
    change _ = algebraMap K (L K) (ξ ^ (∑ j : Fin 3, a j * J (J.symm g) j).val) • x at hUse
    simpa only [J.apply_symm_apply, IsScalarTower.algebraMap_smul (L K)] using hUse
  · intro h σ
    have hUse := h (J (.ofMul σ))
    change cotangentOfAlgHom ((J.symm (J (.ofMul σ))).toMul.restrictScalars K).toAlgHom x = _ at hUse
    rw [J.symm_apply_apply] at hUse
    change cotangentOfAlgHom (σ.restrictScalars K).toAlgHom x =
      ξ ^ (∑ j : Fin 3, a j * J (.ofMul σ) j).val • x at hUse
    simpa only [IsScalarTower.algebraMap_smul (L K)] using hUse

end

end Uniruledness.AbelianCover
