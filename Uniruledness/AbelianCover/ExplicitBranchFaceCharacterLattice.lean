import Uniruledness.AbelianCover.ExplicitBranchFacePolynomialRestriction
import Uniruledness.AbelianCover.ExplicitBranchPolynomialCharacterLattice
import Uniruledness.AbelianCover.NormalizationFaceCotangentCoordinates

/-!
# The regular rational character lattice on every affine toric face
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance faceLatticeIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev A := MvPolynomial (Fin 3) K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)

local instance faceLatticeBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance faceLatticeCoverAlgebra : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (toricStructureMap K)

local instance (priority := 10000) faceLatticeGroundSMul : SMul K (L K) :=
  (faceLatticeCoverAlgebra K).toSMul

local instance (priority := 10000) faceLatticeFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance faceLatticeCoverTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

local instance faceLatticeDomain (s : FanFace) : IsDomain (ChartRing K s.val) := chartRing_isDomain K s.val

/-- The coefficient structure on the cover field induced by a toric face. -/
abbrev hBranchFaceCoverFieldAlgebra (s : FanFace) : Algebra (ChartRing K s.val) (L K) :=
  ((algebraMap (F K) (L K)).comp (branchLogFaceFieldMap K s)).toAlgebra

/-- The face coefficient map into the cover field preserves ground scalars. -/
abbrev hBranchFaceGroundCoverTower (s : FanFace) :
    letI := hBranchFaceCoverFieldAlgebra K s
    letI : SMul (ChartRing K s.val) (L K) := (hBranchFaceCoverFieldAlgebra K s).toSMul
    IsScalarTower K (ChartRing K s.val) (L K) := by
  let B := ChartRing K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := hBranchFaceCoverFieldAlgebra K s
  letI : SMul B (L K) := (hBranchFaceCoverFieldAlgebra K s).toSMul
  exact IsScalarTower.of_algebraMap_eq (R := K) (S := B) (A := L K) (fun z => by
    change algebraMap K (L K) z = algebraMap (F K) (L K) (algebraMap B (F K) (algebraMap K B z))
    rw [← IsScalarTower.algebraMap_apply K B (F K), ← IsScalarTower.algebraMap_apply K (F K) (L K)])

private abbrev faceBranches (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :=
  restrictChartRing K hi ∘ hBranchChartSections K i

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationFaceBranchAlgHom_coeff (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (x : ChartRing K s.val) :
    letI := hBranchFaceCoverFieldAlgebra K s
    normalizationFaceBranchAlgHom K i s hi hζ (algebraMap _ (BranchAlgebra (faceBranches K i s hi)) x) =
      algebraMap (ChartRing K s.val) (L K) x := by
  letI := hBranchFaceCoverFieldAlgebra K s
  let p := branchLogFaceFieldMap K s
  let χ := hBranchGenericFiberEquiv K i hζ
  rw [normalizationFaceBranchAlgHom_apply]
  change χ (branchAlgebraMap p _ (algebraMap (ChartRing K s.val) _ x)) =
    algebraMap (F K) (L K) (p x)
  rw [branchAlgebraMap_algebraMap]
  change χ (algebraMap (F K) (BranchAlgebra (hBranchFunctionFieldValue K i)) (p x)) = _
  exact χ.commutes (p x)

set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting from a maximal chart to any of its toric faces
identifies the regular rational weight lattice with its
character function times its logarithmic cotangent module. -/
theorem hBranchFaceCharacterRationalLattice (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :
    let B := ChartRing K s.val
    letI := branchLogFaceAlgebra K s
    letI := hBranchFaceCoverFieldAlgebra K s
    letI : SMul B (L K) := (hBranchFaceCoverFieldAlgebra K s).toSMul
    letI := branchLogFaceScalarTower K s
    letI := branchLogFaceIsFractionRing K s
    letI : IsScalarTower B (F K) (L K) :=
      IsScalarTower.of_algebraMap_eq (R := B) (S := F K) (A := L K) (fun _ => rfl)
    letI := hBranchFaceGroundCoverTower K s
    let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
    let b := faceBranches K i s hi
    let p := normalizationFaceBranchAlgHom K i s hi hζ
    let E := normalizationRationalWeightLattice K hξ a
    branchRegularRationalLattice b p (normalizationFaceBranchAlgHom_coeff K i s hi hζ) ⊓
      E.restrictScalars B =
      (equationLogCotangent K B (F K) (fun j : {j : Fin 4 // branchResidue a j ≠ 0} => b j.val)).map
        (hBranchGenericCharacterFunction K i hζ a •
          (KaehlerDifferential.map K K (F K) (L K)).restrictScalars B) := by
  let A₀ := A K
  let B := ChartRing K s.val
  let F₀ := F K
  let L₀ := L K
  letI := hBranchPolynomialFieldAlgebra K i
  letI := hBranchPolynomialCoverFieldAlgebra K i
  letI : SMul A₀ L₀ := (hBranchPolynomialCoverFieldAlgebra K i).toSMul
  letI := hBranchPolynomialFieldScalarTower K i
  letI := hBranchPolynomialField_isFractionRing K i
  letI := branchLogFaceAlgebra K s
  letI := hBranchFaceCoverFieldAlgebra K s
  letI : SMul B L₀ := (hBranchFaceCoverFieldAlgebra K s).toSMul
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  letI : IsScalarTower A₀ F₀ L₀ :=
    IsScalarTower.of_algebraMap_eq (R := A₀) (S := F₀) (A := L₀) (fun _ => rfl)
  letI : IsScalarTower B F₀ L₀ :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := F₀) (A := L₀) (fun _ => rfl)
  letI := hBranchPolynomialCoverFieldScalarTower K i
  letI := hBranchFaceGroundCoverTower K s
  let l := hBranchPolynomialToFace K i s hi
  letI : Algebra A₀ B := l.toRingHom.toAlgebra
  letI : SMul A₀ B := l.toRingHom.toAlgebra.toSMul
  letI : IsScalarTower K A₀ B :=
    IsScalarTower.of_algebraMap_eq (R := K) (S := A₀) (A := B) (fun z => (l.commutes z).symm)
  letI : IsScalarTower A₀ B F₀ := IsScalarTower.of_algebraMap_eq (R := A₀) (S := B) (A := F₀) (fun z =>
    (hBranchPolynomialToFace_functionField K i s hi z).symm)
  letI : IsScalarTower A₀ B L₀ := IsScalarTower.of_algebraMap_eq (R := A₀) (S := B) (A := L₀) (fun z => by
    change algebraMap F₀ L₀ (algebraMap A₀ F₀ z) = algebraMap F₀ L₀ (algebraMap B F₀ (algebraMap A₀ B z))
    rw [← IsScalarTower.algebraMap_apply A₀ B F₀])
  let r := hBranchPolynomialFaceDenominator K i s
  letI : IsLocalization.Away r B := hBranchPolynomialToFace_isLocalization K i s hi
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let a₀ := hBranchPolynomialSection K i
  let p := hBranchPolynomialFrameGenericMap K i hζ
  let a₁ := algebraMap A₀ B ∘ a₀
  let b := faceBranches K i s hi
  let q := normalizationFaceBranchAlgHom K i s hi hζ
  have ha₁ : a₁ = b := funext (hBranchPolynomialToFace_section K i s hi)
  have hA : algebraMap A₀ F₀ ∘ a₀ = hBranchFunctionFieldValue K i :=
    funext (hBranchPolynomialSection_functionField K i)
  have hAB : algebraMap B F₀ ∘ a₁ = algebraMap A₀ F₀ ∘ a₀ :=
    funext fun j => (IsScalarTower.algebraMap_apply A₀ B F₀ (a₀ j)).symm
  let e' := hBranchGenericFiberAtEquations K i (algebraMap B F₀ ∘ a₁) (hAB.trans hA) hζ
  let q' := branchGenericAlgHom (K := K) a₁ e'
  let χ (z : CoverCharacter →₀ F₀) := hBranchGenericFiberEquiv K i hζ
    ((branchAlgebraCoordinates (hBranchFunctionFieldValue K i)).symm z)
  have hComp : q'.comp (branchAlgebraBaseChangeAlgHom (K := K) (B := B) a₀) = p := by
    apply branchGenericAlgHom_baseChange (F := F₀) a₀ χ p q'
    · intro z
      exact hBranchGenericFiberAtEquations_apply K i _ hA hζ _
    · intro z
      exact hBranchGenericFiberAtEquations_apply K i _ (hAB.trans hA) hζ _
  have hq' (z : B) : q' (algebraMap B (BranchAlgebra a₁) z) = algebraMap B L₀ z :=
    branchGenericAlgHom_algebraMap (K := K) a₁ e' z
  let y := hBranchGenericCharacterFunction K i hζ a
  let E := normalizationRationalWeightLattice K hξ a
  let t := fun j : {j : Fin 4 // branchResidue a j ≠ 0} => a₀ j.val
  have h := branchCharacterRationalLattice_away a₀ t y E p
    (hBranchPolynomialFrameGenericMap_coeff K i hζ) r (hBranchPolynomialToFace_injective K i s hi)
    q' hq' hComp (hBranchPolynomialCharacterRationalLattice K i hξ a)
  have hqEval (z : BranchAlgebra a₁) :
      q' z = hBranchGenericFiberEquiv K i hζ (branchAlgebraMap (algebraMap B F₀) a₁ z) :=
    hBranchGenericFiberAtEquations_apply K i _ (hAB.trans hA) hζ _
  have hTrans (c : Fin 4 → B) (hc : c = b) (q'' : BranchAlgebra c →ₐ[K] L₀)
      (hcq : ∀ z, q'' z = hBranchGenericFiberEquiv K i hζ (branchAlgebraMap (algebraMap B F₀) c z))
      (hb : ∀ z : B, q'' (algebraMap B (BranchAlgebra c) z) = algebraMap B L₀ z) :
      branchRegularRationalLattice c q'' hb = branchRegularRationalLattice b q
        (normalizationFaceBranchAlgHom_coeff K i s hi hζ) := by
    subst c
    have hEq : q'' = q := AlgHom.ext fun z =>
      (hcq z).trans (normalizationFaceBranchAlgHom_apply K i s hi hζ z).symm
    subst q''
    rfl
  rw [hTrans a₁ ha₁ q' hqEval hq'] at h
  have hT : algebraMap A₀ B ∘ t = fun j => b j.val :=
    funext fun j => congrFun ha₁ j.val
  rw [hT] at h
  exact h

end

end Uniruledness.AbelianCover
