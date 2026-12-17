import Uniruledness.AbelianCover.ExplicitKummerRationalCotangentCharacters

/-!
# Cartier transitions for rational Kummer eigendifferentials
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance rationalKummerFrameIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance rationalKummerFrameBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

private theorem branchBasis_coefficient_smul (s : Fin 4 → F K) (a : CoverCharacter) (r : F K) :
    branchBasis s a r = r • branchBasis s a 1 := by
  apply (branchAlgebraCoordinates s).injective
  rw [map_smul]
  change Finsupp.single a r = r • (Finsupp.single a 1 : CoverCharacter →₀ F K)
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
theorem hBranchGenericCharacterTransition_eq (a : CoverCharacter) (i j : MaximalChart) :
    toricFunctionFieldTransition K (divisorUnitCocycle K (branchCharacterDivisor a)) i j =
      (hBranchGenericTransition K i j)⁻¹ ^ characterDegree a := by
  let s := overlapFace i j
  let p := branchLogFaceFieldMap K s
  let hi : s.val ⊆ chartFacets i := Finset.inter_subset_left
  let hj : s.val ⊆ chartFacets j := Finset.inter_subset_right
  change Units.map p.toMonoidHom (divisorTransition K (branchCharacterDivisor a) hi hj) =
    (Units.map p.toMonoidHom (divisorTransition K (boundaryDivisor 5) hi hj))⁻¹ ^ characterDegree a
  rw [branchCharacterDivisor_transition, map_pow, map_inv]

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The chosen rational eigenfunctions have the same Cartier transition
as their character summands in the direct image of the structure sheaf. -/
theorem hBranchGenericCharacterFunction_reframe (a : CoverCharacter) (i j : MaximalChart)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    hBranchGenericCharacterFunction K j hζ a =
      algebraMap (F K) (L K) (toricFunctionFieldTransition K (divisorUnitCocycle K (branchCharacterDivisor a)) i j) *
        hBranchGenericCharacterFunction K i hζ a := by
  let s := hBranchFunctionFieldValue K j
  let v := hBranchGenericTransition K i j
  let q : F K := (↑v⁻¹ : F K) ^ characterDegree a
  have h := (hBranchGenericFiberEquiv_frameChange K i j hζ (branchBasis s a 1)).symm
  rw [branchFrameEquiv_basis, mul_one] at h
  change hBranchGenericCharacterFunction K j hζ a =
    hBranchGenericFiberEquiv K i hζ (branchBasis (hBranchFunctionFieldValue K i) a q) at h
  rw [branchBasis_coefficient_smul, map_smul, Algebra.smul_def] at h
  change hBranchGenericCharacterFunction K j hζ a = algebraMap (F K) (L K) q *
    hBranchGenericCharacterFunction K i hζ a at h
  rw [hBranchGenericCharacterTransition_eq K a i j, Units.val_pow_eq_pow_val]
  exact h

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Dividing an eigendifferential by the character eigenfunction in a
different chart changes its rational base coefficients by the expected
Cartier transition. -/
theorem hBranchGenericCotangent_reframe (a : CoverCharacter) (i j : MaximalChart)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (x : Ω[F K⁄K]) :
    hBranchGenericCharacterFunction K j hζ a • KaehlerDifferential.map K K (F K) (L K) x =
      hBranchGenericCharacterFunction K i hζ a •
        KaehlerDifferential.map K K (F K) (L K)
          ((toricFunctionFieldTransition K (divisorUnitCocycle K (branchCharacterDivisor a)) i j : F K) • x) := by
  let t := (toricFunctionFieldTransition K (divisorUnitCocycle K (branchCharacterDivisor a)) i j : F K)
  let p := KaehlerDifferential.map K K (F K) (L K)
  have hp : p (t • x) = algebraMap (F K) (L K) t • p x := by
    rw [map_smul]
    exact (IsScalarTower.algebraMap_smul (L K) t (p x)).symm
  rw [hBranchGenericCharacterFunction_reframe K a i j hζ]
  change (algebraMap (F K) (L K) t * hBranchGenericCharacterFunction K i hζ a) • p x =
    hBranchGenericCharacterFunction K i hζ a • p (t • x)
  rw [hp, mul_smul, smul_comm (algebraMap (F K) (L K) t)]

end

end Uniruledness.AbelianCover
