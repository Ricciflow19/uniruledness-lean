import Uniruledness.AbelianCover.RationalCotangentCharacterEigenspaces
import Uniruledness.AbelianCover.ExplicitBranchLogCotangentLocalization
import Uniruledness.AbelianCover.ToricFaceCotangentBasis

/-!
# Rational differential eigenspaces of the explicit Kummer cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance rationalKummerBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance rationalKummerBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

local instance rationalKummerCoverAlgebra : Algebra K (L K) :=
  ((algebraMap (F K) (L K)).comp (hBranchGroundFieldMap K)).toAlgebra

local instance rationalKummerScalarTower : IsScalarTower K (F K) (L K) := by
  apply IsScalarTower.of_algebraMap_eq
  intro t
  rfl

local instance rationalKummerFaceDomain (s : FanFace) : IsDomain (ChartRing K s.val) :=
  chartRing_isDomain K s.val

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A regular toric cotangent basis yields a basis of the common
function-field cotangent module. -/
def toricFunctionFieldCotangentBasis (i : MaximalChart) :
    Module.Basis (Fin 3) (F K) Ω[F K⁄K] := by
  let s := maximalFace i
  let A := ChartRing K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  let m := nonZeroDivisors A
  let f := KaehlerDifferential.map K K A (F K)
  letI : IsLocalizedModule m f := KaehlerDifferential.isLocalizedModule_map K A (F K) m
  exact (toricFaceCotangentBasis K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i)).ofIsLocalizedModule (F K) m f

variable [CharZero (F K)]

/-- The rational eigenfunction given by the character basis section in one frame. -/
def hBranchGenericCharacterFunction (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (a : CoverCharacter) :
    L K :=
  hBranchGenericFiberEquiv K i hζ (branchBasis (hBranchFunctionFieldValue K i) a 1)

theorem hBranchGenericCharacterFunction_ne_zero (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (a : CoverCharacter) : hBranchGenericCharacterFunction K i hζ a ≠ 0 := by
  intro h
  have h₀ : branchBasis (hBranchFunctionFieldValue K i) a 1 = 0 :=
    (hBranchGenericFiberEquiv K i hζ).injective (by
      rw [map_zero]
      exact h)
  have h₁ := congrArg (fun x => branchAlgebraCoordinates (hBranchFunctionFieldValue K i) x a) h₀
  change (Finsupp.single a 1 : CoverCharacter →₀ F K) a = 0 at h₁
  simp at h₁

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The a-eigenspace of the actual Kummer function-field cotangent
module consists of the chosen a-eigenfunction times all pulled-back
rational differentials from the toric base. -/
theorem hBranchGenericCotangent_eigen_iff (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (a : CoverCharacter) (x : Ω[L K⁄K]) :
    (∀ g : CoverCharacter,
      cotangentOfAlgHom (((hBranchKummerGaloisEquiv K hζ).symm g).toMul.restrictScalars K).toAlgHom x =
        algebraMap (F K) (L K) (ζ ^ (∑ j : Fin 3, a j * g j).val) • x) ↔
      ∃ u : Ω[F K⁄K], x = hBranchGenericCharacterFunction K i hζ a •
        KaehlerDifferential.map K K (F K) (L K) u := by
  letI : IsGalois (F K) (L K) := ⟨⟩
  let E := hBranchKummerGaloisEquiv K hζ
  let y := hBranchGenericCharacterFunction K i hζ a
  let w (σ : Gal(L K/F K)) :=
    algebraMap (F K) (L K) (ζ ^ (∑ j : Fin 3, a j * E (.ofMul σ) j).val)
  have hY (σ : Gal(L K/F K)) : σ y = w σ * y := by
    have hs := hBranchGenericFiberEquiv_deck_basis K i hζ (E (.ofMul σ)) a 1
    change (E.symm (E (.ofMul σ))).toMul y = w σ * y at hs
    simpa only [AddEquiv.symm_apply_apply, Additive.toMul_ofMul] using hs
  rw [← rationalCotangentEigen_iff_mul_base (toricFunctionFieldCotangentBasis K i) w
    (hBranchGenericCharacterFunction_ne_zero K i hζ a) hY]
  constructor
  · intro hx σ
    have h := hx (E (.ofMul σ))
    change cotangentOfAlgHom ((E.symm (E (.ofMul σ))).toMul.restrictScalars K).toAlgHom x = w σ • x at h
    simpa only [AddEquiv.symm_apply_apply, Additive.toMul_ofMul] using h
  · intro hx g
    have h := hx (E.symm g).toMul
    change cotangentOfAlgHom ((E.symm g).toMul.restrictScalars K).toAlgHom x = w (E.symm g).toMul • x at h
    simpa only [w, Additive.ofMul_toMul, AddEquiv.apply_symm_apply] using h

end

end Uniruledness.AbelianCover
