import Uniruledness.AbelianCover.BranchCharacterRationalDescent
import Uniruledness.AbelianCover.BranchGenericCotangentChartMaps
import Uniruledness.AbelianCover.BranchGenericCotangentDeckAction
import Uniruledness.AbelianCover.ExplicitBranchPolynomialFractionField
import Uniruledness.AbelianCover.ExplicitBranchPrincipalEtaleCover
import Uniruledness.AbelianCover.ExplicitKummerGenericEquationFrames
import Uniruledness.AbelianCover.MixedBranchGenericCotangentEmbedding
import Uniruledness.AbelianCover.MixedBranchRationalWeightLattice
import Uniruledness.AbelianCover.NormalizationRationalWeightLattices
import Uniruledness.AbelianCover.PrincipalAwayFractionField

/-!
# The actual character lattice on every maximal polynomial chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Uniruledness.AppendixA
open scoped BigOperators

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance polynomialLatticeIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev A := MvPolynomial (Fin 3) K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance polynomialLatticeGroundField : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance polynomialLatticeGroundCover : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (toricStructureMap K)

local instance (priority := 10000) polynomialLatticeGroundSMul : SMul K (L K) :=
  (polynomialLatticeGroundCover K).toSMul

local instance (priority := 10000) polynomialLatticeFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance polynomialLatticeGroundTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

/-- The embedding of the polynomial coefficients into the cover field. -/
abbrev hBranchPolynomialCoverFieldAlgebra (i : MaximalChart) : Algebra (A K) (L K) :=
  ((algebraMap (F K) (L K)).comp (hBranchPolynomialFieldMap K i)).toAlgebra

/-- The fixed Kummer frame read in the polynomial chart's equations. -/
def hBranchPolynomialFrameGenericEquiv (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    letI := hBranchPolynomialFieldAlgebra K i
    BranchAlgebra (algebraMap (A K) (F K) ∘ hBranchPolynomialSection K i) ≃ₐ[F K] L K :=
  hBranchGenericFiberAtEquations K i _ (funext (hBranchPolynomialSection_functionField K i)) hζ

/-- Evaluate the branch algebra of a polynomial chart in the generic field. -/
def hBranchPolynomialFrameGenericMap (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    BranchAlgebra (hBranchPolynomialSection K i) →ₐ[K] L K := by
  letI := hBranchPolynomialFieldAlgebra K i
  letI := hBranchPolynomialFieldScalarTower K i
  exact branchGenericAlgHom (K := K) (hBranchPolynomialSection K i) (hBranchPolynomialFrameGenericEquiv K i hζ)

theorem hBranchPolynomialFrameGenericMap_coeff (i : MaximalChart) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3)
    (x : A K) :
    letI := hBranchPolynomialCoverFieldAlgebra K i
    hBranchPolynomialFrameGenericMap K i hζ (algebraMap (A K) (BranchAlgebra (hBranchPolynomialSection K i)) x) =
      algebraMap (A K) (L K) x := by
  letI := hBranchPolynomialFieldAlgebra K i
  letI := hBranchPolynomialFieldScalarTower K i
  exact branchGenericAlgHom_algebraMap (K := K) _ (hBranchPolynomialFrameGenericEquiv K i hζ) x

set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a maximal polynomial chart of the explicit toric cover, regular
forms of a specified rational weight are the corresponding character
function times the logarithmic lattice of the active branches. -/
theorem hBranchPolynomialCharacterRationalLattice (i : MaximalChart)
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :
    letI := hBranchPolynomialFieldAlgebra K i
    letI := hBranchPolynomialCoverFieldAlgebra K i
    letI := hBranchPolynomialFieldScalarTower K i
    letI : IsScalarTower (A K) (F K) (L K) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : IsScalarTower K (A K) (L K) := IsScalarTower.of_algebraMap_eq (fun k => by
      change algebraMap K (L K) k = algebraMap (F K) (L K) (algebraMap (A K) (F K) (algebraMap K (A K) k))
      rw [← IsScalarTower.algebraMap_apply K (A K) (F K), ← IsScalarTower.algebraMap_apply K (F K) (L K)])
    letI := hBranchPolynomialField_isFractionRing K i
    let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
    let s := hBranchPolynomialSection K i
    let p := hBranchPolynomialFrameGenericMap K i hζ
    let E := normalizationRationalWeightLattice K hξ a
    let t := fun b : {b : Fin 4 // branchResidue a b ≠ 0} => s b.val
    branchRegularRationalLattice s p (hBranchPolynomialFrameGenericMap_coeff K i hζ) ⊓ E.restrictScalars (A K) =
      (equationLogCotangent K (A K) (F K) t).map
        (hBranchGenericCharacterFunction K i hζ a •
          (KaehlerDifferential.map K K (F K) (L K)).restrictScalars (A K)) := by
  let A₀ := A K
  let F₀ := F K
  let L₀ := L K
  letI := hBranchPolynomialFieldAlgebra K i
  letI := hBranchPolynomialCoverFieldAlgebra K i
  letI := hBranchPolynomialFieldScalarTower K i
  letI : IsScalarTower A₀ F₀ L₀ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower K A₀ L₀ := IsScalarTower.of_algebraMap_eq (fun k => by
    change algebraMap K L₀ k = algebraMap F₀ L₀ (algebraMap A₀ F₀ (algebraMap K A₀ k))
    rw [← IsScalarTower.algebraMap_apply K A₀ F₀, ← IsScalarTower.algebraMap_apply K F₀ L₀])
  letI := hBranchPolynomialField_isFractionRing K i
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let s := hBranchPolynomialSection K i
  let p := hBranchPolynomialFrameGenericMap K i hζ
  let E := normalizationRationalWeightLattice K hξ a
  let t := fun b : {b : Fin 4 // branchResidue a b ≠ 0} => s b.val
  let y := hBranchGenericCharacterFunction K i hζ a
  let Q := hBranchPrincipalEtaleDenominators K i
  let hp := hBranchPolynomialFrameGenericMap_coeff K i hζ
  let m := branchRegularRationalLattice (K := K) (A := A₀) (L := L₀) s p hp
  let n := equationLogCotangent K A₀ F₀ t
  let l : Ω[F₀⁄K] →ₗ[A₀] Ω[L₀⁄K] :=
    y • (KaehlerDifferential.map K K F₀ L₀).restrictScalars A₀
  change m ⊓ E.restrictScalars A₀ = n.map l
  refine rationalCharacterLattice_eq_of_principalCover m (E.restrictScalars A₀) n l Q
    (hBranchPrincipalEtaleDenominators_span_top K i) ?_
  intro q hq x
  obtain ⟨hq₀, c, d, hLoc, hCoord⟩ := hq
  let S := Localization.Away c
  let B := Localization.Away d
  letI : IsLocalization.Away q B := hLoc
  let hAB := principalAway_algebraMap_injective (B := B) q hq₀
  letI : Algebra B F₀ := (principalAwayToFractionField (B := B) (F := F₀) q hq₀).toAlgebra
  letI : IsDomain B := Function.Injective.isDomain _ (principalAwayToFractionField_injective (B := B) (F := F₀) q hq₀)
  letI : IsFractionRing B F₀ := principalAway_isFractionRing (B := B) (F := F₀) q hq₀
  letI : Algebra B L₀ := ((algebraMap F₀ L₀).comp (algebraMap B F₀)).toAlgebra
  letI : IsScalarTower B F₀ L₀ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : IsScalarTower A₀ B F₀ := IsScalarTower.of_algebraMap_eq (fun z =>
    (principalAwayToFractionField_algebraMap (B := B) (F := F₀) q hq₀ z).symm)
  letI : IsScalarTower A₀ B L₀ := IsScalarTower.of_algebraMap_eq (fun z => by
    change algebraMap F₀ L₀ (algebraMap A₀ F₀ z) = algebraMap F₀ L₀ (algebraMap B F₀ (algebraMap A₀ B z))
    rw [← IsScalarTower.algebraMap_apply A₀ B F₀])
  letI : IsScalarTower K A₀ B := IsScalarTower.of_algebraMap_eq (fun k => by
    rw [IsScalarTower.algebraMap_apply K S B, IsScalarTower.algebraMap_apply K A₀ S,
      ← IsScalarTower.algebraMap_apply A₀ S B])
  letI : IsScalarTower K B F₀ := IsScalarTower.of_algebraMap_eq (fun k => by
    rw [IsScalarTower.algebraMap_apply K A₀ B, ← IsScalarTower.algebraMap_apply A₀ B F₀,
      ← IsScalarTower.algebraMap_apply K A₀ F₀])
  letI : IsScalarTower K B L₀ := IsScalarTower.of_algebraMap_eq (fun k => by
    change algebraMap K L₀ k = algebraMap F₀ L₀ (algebraMap B F₀ (algebraMap K B k))
    rw [← IsScalarTower.algebraMap_apply K B F₀, ← IsScalarTower.algebraMap_apply K F₀ L₀])
  let b := algebraMap A₀ B ∘ s
  have hABF : algebraMap B F₀ ∘ b = algebraMap A₀ F₀ ∘ s := by
    funext j
    exact (IsScalarTower.algebraMap_apply A₀ B F₀ (s j)).symm
  have hF : algebraMap A₀ F₀ ∘ s = hBranchFunctionFieldValue K i :=
    funext (hBranchPolynomialSection_functionField K i)
  let e' := hBranchGenericFiberAtEquations K i (algebraMap B F₀ ∘ b) (hABF.trans hF) hζ
  let p' := branchGenericAlgHom (K := K) b e'
  let χ (z : CoverCharacter →₀ F₀) := hBranchGenericFiberEquiv K i hζ
    ((branchAlgebraCoordinates (hBranchFunctionFieldValue K i)).symm z)
  have hCompat : p'.comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) s) = p := by
    apply branchGenericAlgHom_baseChange (F := F₀) s χ p p'
    · intro z
      exact hBranchGenericFiberAtEquations_apply K i _ hF hζ _
    · intro z
      exact hBranchGenericFiberAtEquations_apply K i _ (hABF.trans hF) hζ _
  have hp' (b₀ : B) : p' (algebraMap B (BranchAlgebra b) b₀) = algebraMap B L₀ b₀ :=
    branchGenericAlgHom_algebraMap (K := K) b e' b₀
  refine branchCharacterLocalDenominators_iff (K := K) (A := A₀) (B := B) (F := F₀) (L := L₀)
    s t y E p hp q hAB p' hp' hCompat ?_ x
  have hMap : algebraMap A₀ B = (algebraMap S B).comp (algebraMap A₀ S) :=
    IsScalarTower.algebraMap_eq A₀ S B
  obtain ⟨π, v, J, r, hv, hr, hu, he⟩ := hCoord
  have hv' : b (π 3) = (v : B) := by simpa only [b, s, hMap] using hv
  have hr' (j : Fin 3) (hj : j ∈ J) : r j = branchLocalRatio (b ∘ π) v j := by
    simpa only [b, s, hMap] using hr j hj
  have hu' (j : Fin 3) (hj : j ∉ J) : IsUnit (branchLocalRatio (b ∘ π) v j) := by
    simpa only [b, s, hMap] using hu j hj
  letI : Etale (cubeChartCoordinateMap K B r) := he
  have hb (j : Fin 4) : b j ≠ 0 := by
    intro hz
    have h := congrFun (hABF.trans hF) j
    change algebraMap B F₀ (b j) = hBranchFunctionFieldValue K i j at h
    rw [hz, map_zero] at h
    exact hBranchFunctionFieldValue_ne_zero K i j h.symm
  let σ (g : CoverCharacter) := ((hBranchKummerGaloisEquiv K hζ).symm g).toMul
  have hσ (g a₀ : CoverCharacter) (z : F₀) :
      σ g (e' (branchBasis (algebraMap B F₀ ∘ b) a₀ z)) =
        algebraMap F₀ L₀ (algebraMap K F₀ (ξ ^ (∑ j : Fin 3, a₀ j * g j).val)) *
          e' (branchBasis (algebraMap B F₀ ∘ b) a₀ z) := by
    rw [map_pow]
    exact hBranchGenericFiberAtEquations_deck_basis K i _ (hABF.trans hF) hζ g a₀ z
  have hy : p' (branchBasis b a 1) = y := by
    rw [show p' = branchGenericAlgHom (K := K) b e' from rfl, branchGenericAlgHom_basis,
      map_one, hBranchGenericFiberAtEquations_basis_one]
    rfl
  have hY (g : CoverCharacter) : σ g (p' (branchBasis b a 1)) =
      algebraMap K L₀ (ξ ^ (∑ j : Fin 3, a j * g j).val) * p' (branchBasis b a 1) := by
    rw [show p' = branchGenericAlgHom (K := K) b e' from rfl, branchGenericAlgHom_basis, map_one,
      hσ, ← IsScalarTower.algebraMap_apply K F₀ L₀]
  have hInj : Function.Injective (cotangentOfAlgHom p') :=
    mixedBranchGenericCotangent_injective (K := K) (A := B) (F := F₀) (L := L₀)
      b e' π v hv' r J hr' hu'
  have hComm (g : CoverCharacter) :
      p'.comp ((branchAlgebraCharacterAction b hξ g).restrictScalars K) =
        ((σ g).restrictScalars K).toAlgHom.comp p' :=
    branchGenericAlgHom_intertwines (K := K) (A := B) (F := F₀) (L := L₀)
      b e' hξ g (σ g) (hσ g)
  have hMixed (η : Ω[L₀⁄K]) :=
    mixedBranchRationalWeightLattice_iff (K := K) (A := B) (F := F₀) (L := L₀)
      b hb π v hv' r J hr' hu' hξ a p' hp' hInj σ hComm hY η
  ext η
  change (η ∈ branchRegularRationalLattice b p' hp' ∧ η ∈ E) ↔ _
  rw [branchRegularRationalLattice_mem_iff, normalizationRationalWeightLattice_mem_iff]
  simpa only [hy] using hMixed η

end

end Uniruledness.AbelianCover
