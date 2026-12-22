import Uniruledness.AbelianCover.NormalizationCharacterCechRationalMap
import Uniruledness.AbelianCover.NormalizationCotangentRationalDeck
import Uniruledness.AbelianCover.NormalizationRationalWeightLattices

/-!
# Regular rational character forms as the intersection of two images
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance rationalImageIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance rationalImageGroundBase : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance rationalImageGround : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (f K)

local instance (priority := 10000) rationalImageGroundSMul : SMul K (L K) :=
  (rationalImageGround K).toSMul

local instance (priority := 10000) rationalImageFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance rationalImageTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The rational image of one actual character on an open of the base. -/
def normalizationCharacterRationalMap {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter)
    (U : (X K).Opens) [Nonempty U] :
    (normalizationCotangentCharacterPresheaf K hξ a).obj (op U) →ₗ[K] Ω[L K⁄K] :=
  (normalizationCotangentRationalMap K (X K) (L K) (f K) U).comp
    (((simultaneousEigenPresheafInclusion (normalizationCotangentPresheafOnBase K)
      (normalizationCotangentCharacterDeck K hξ)
      (fun g => ξ ^ (∑ j : Fin 3, a j * g j).val)).app (op U)).hom)

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- An actual affine normalization character form is precisely a
regular differential whose rational image has that character. -/
theorem normalizationCharacterRationalMap_mem_iff {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter)
    (U : (X K).Opens) [Nonempty U] (hU : IsAffineOpen U) (x : Ω[L K⁄K]) :
    x ∈ (normalizationCharacterRationalMap K hξ a U).range ↔
      x ∈ (normalizationCotangentRationalMap K (X K) (L K) (f K) U).range ∧
      x ∈ normalizationRationalWeightLattice K hξ a := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  letI : Smooth (fieldNormalizationMap (X K) (L K) ≫ f K) := hBranchToricKummerCover_smooth K hζ
  let E := hBranchKummerGaloisEquiv K hζ
  let R := normalizationCotangentRationalMap K (X K) (L K) (f K) U
  let Q := (normalizationCotangentPresheafOnBase K).obj (op U)
  let w (g : CoverCharacter) := ξ ^ (∑ j : Fin 3, a j * g j).val
  have h (z : Q) (g : CoverCharacter) :
      (normalizationCotangentCharacterDeck K hξ g).app (op U) z = w g • z ↔
        cotangentOfAlgHom (((E.symm g).toMul).restrictScalars K).toAlgHom (R z) = w g • R z := by
    let σ := (E.symm g).toMul
    have he : normalizationFieldDeckAlgHom K (X K) (L K) (f K) σ U hU =
        (σ.restrictScalars K).toAlgHom := AlgHom.ext fun _ => rfl
    simpa only [normalizationCotangentCharacterDeck, he] using
      (normalizationCotangentRationalMap_eigen_iff K (X K) (L K) (f K) σ U hU (w g) z)
  rw [normalizationRationalWeightLattice_mem_iff]
  constructor
  · rintro ⟨z, hz⟩
    change R z.val = x at hz
    subst x
    refine ⟨⟨z.val, rfl⟩, fun g => ?_⟩
    exact (h z.val g).mp (z.property g)
  · rintro ⟨⟨z, rfl⟩, hz⟩
    refine ⟨⟨z, fun g => (h z g).mpr (hz g)⟩, rfl⟩

end

end Uniruledness.AbelianCover
