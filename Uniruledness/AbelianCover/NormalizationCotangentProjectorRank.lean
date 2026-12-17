import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentCharacters
import Uniruledness.AbelianCover.NormalizationFieldGroundComparison
import Uniruledness.AbelianCover.NormalizationVertexCotangentProjective
import Uniruledness.AbelianCover.ProjectiveFiberRank

/-!
# Rank-three projectors on the actual affine normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA
open scoped TensorProduct

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev p := toricKummerCoverMap K (hBranchRatio K)

local instance projectorBaseGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra
local instance projectorCoverGround : Algebra K (L K) := normalizationFieldGroundAlgebra K (X K) (L K) (f K)
local instance (priority := 10000) projectorGroundSMul : SMul K (L K) :=
  (projectorCoverGround K).toSMul
local instance (priority := 10000) projectorFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul
local instance projectorGroundTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

variable [CharZero (F K)]

private abbrev B (U : (X K).Opens) :=
  (normalizationSectionsOverBase K (X K) (L K) (f K)).obj (op U)

set_option maxHeartbeats 8500000 in
set_option maxRecDepth 3072 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine open of the base, the normalization cotangent module
splits off from a finite free module with projector of trace three. -/
theorem normalizationAffineCotangent_retract_with_trace_three
    (U : (X K).Opens) (hU : IsAffineOpen U) [Nonempty U]
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    ∃ (m : ℕ) (l : Ω[B K U⁄K] →ₗ[B K U] (Fin m → B K U))
      (r : (Fin m → B K U) →ₗ[B K U] Ω[B K U⁄K]),
      r.comp l = LinearMap.id ∧ LinearMap.trace (B K U) (Fin m → B K U) (l.comp r) = 3 := by
  let β := normalizationSectionFieldAlgHom K (X K) (L K) (f K) U
  letI : Algebra (B K U) (L K) := β.toRingHom.toAlgebra
  letI : SMul (B K U) (L K) := (inferInstance : Algebra (B K U) (L K)).toSMul
  letI : IsScalarTower K (B K U) (L K) :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := B K U) (A := L K) fun x => (β.commutes x).symm
  letI : IsFractionRing (B K U) (L K) := normalizationSectionsToField_isFractionRing (X K) (L K) U hU
  letI : IsDomain (B K U) := Function.Injective.isDomain β.toRingHom (IsFractionRing.injective (B K U) (L K))
  haveI : Smooth (p K ≫ f K) := hBranchToricKummerCover_smooth K hζ
  letI : Algebra.Smooth K (B K U) :=
    smoothSchemeAffineGroundSections K (p K ≫ f K) (p K ⁻¹ᵁ U) (hU.preimage (p K))
  obtain ⟨m, l, r, h⟩ := moduleFiniteProjective_exists_finiteFreeRetract
    (R := B K U) (M := Ω[B K U⁄K]) inferInstance
  refine ⟨m, l, r, h, ?_⟩
  letI : Algebra.FormallyEtale (B K U) (L K) :=
    Algebra.FormallyEtale.of_isLocalization (Rₘ := L K) (nonZeroDivisors (B K U))
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K (B K U) (L K)
  let b := rationalCotangentBasis (L := L K) (toricFunctionFieldCotangentBasis K 0)
  have hRank : Module.finrank (L K) (L K ⊗[B K U] Ω[B K U⁄K]) = 3 := by
    rw [E.finrank_eq, Module.finrank_eq_card_basis b, Fintype.card_fin]
  simpa using trace_projectiveSummand_eq_genericFinrank l r h 3 hRank

end

end Uniruledness.AbelianCover
