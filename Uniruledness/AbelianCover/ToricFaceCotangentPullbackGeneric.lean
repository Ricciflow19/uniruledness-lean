import Uniruledness.AbelianCover.CotangentAlgebraEquivalences
import Uniruledness.AbelianCover.ExplicitBranchFaceCharacterLattice
import Uniruledness.AbelianCover.NormalizationCotangentPullbackGeneric
import Uniruledness.AbelianCover.SchemeAffineChartSectionAlgebra

/-!
# Generic evaluation of the pullback of differentials from a toric face
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance facePullbackIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev p := fieldNormalizationMap (X K) (L K)

local instance facePullbackImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance facePullbackSpecNonempty (s : FanFace) : Nonempty (faceScheme K s.val) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  infer_instance

local instance facePullbackNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

local instance facePullbackBaseGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance facePullbackCoverGround : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (f K)

local instance (priority := 10000) facePullbackGroundSMul : SMul K (L K) :=
  (facePullbackCoverGround K).toSMul

local instance (priority := 10000) facePullbackFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance facePullbackGroundTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate algebra of a toric face is the actual ring of
sections on its image, over the coefficient field. -/
def toricFaceSectionAlgEquiv (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    ChartRing K s.val ≃ₐ[K] (schemeSectionsOver K (f K)).obj (op (toricFaceOpen K s)) := by
  let j : Spec (CommRingCat.of (ChartRing K s.val)) ⟶ X K := toricFaceInclusion K s
  letI : IsOpenImmersion j := facePullbackImmersion K s
  have hj : toricFaceInclusion K s ≫ toricStructureMap K = faceStructureMap K s.val := calc
    _ = (faceMap K hi ≫ maximalChartInclusion K i) ≫ toricStructureMap K :=
      congrArg (fun b : faceScheme K s.val ⟶ X K => b ≫ toricStructureMap K)
        (faceMap_comp_maximalChartInclusion K s i hi).symm
    _ = _ := by rw [Category.assoc, maximalChartInclusion_comp_structureMap, faceMap_comp_structureMap]
  exact schemeAffineChartSectionAlgEquiv K (f K) (CommRingCat.of (ChartRing K s.val)) j hj

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- In the common function field, actual pullback from a toric face
is the composition of the two field maps on Kähler differentials. -/
theorem toricFaceCotangentPullbackGeneric (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i)
    (x : Ω[ChartRing K s.val⁄K]) :
    letI := branchLogFaceAlgebra K s
    letI := branchLogFaceScalarTower K s
    normalizationCotangentRationalMap K (X K) (L K) (f K) (toricFaceOpen K s)
      ((schemeCotangentPresheafPullback K (f K) (p K)).app (op (toricFaceOpen K s))
        (cotangentOfAlgEquiv (toricFaceSectionAlgEquiv K i s hi) x)) =
      KaehlerDifferential.map K K (F K) (L K) (KaehlerDifferential.map K K (ChartRing K s.val) (F K) x) := by
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  let B := ChartRing K s.val
  let U := toricFaceOpen K s
  let e := toricFaceSectionAlgEquiv K i s hi
  let a : B →ₐ[K] F K := IsScalarTower.toAlgHom K B (F K)
  let b : F K →ₐ[K] L K := IsScalarTower.toAlgHom K (F K) (L K)
  let q := baseSectionToNormalizationField K (X K) (L K) (f K) U
  have he : q.comp e.toAlgHom = b.comp a := by
    apply AlgHom.ext
    intro z
    change algebraMap (F K) (L K)
        ((X K).germToFunctionField U ((affineChartCoordinates (toricFaceInclusion K s)).hom z)) =
      algebraMap (F K) (L K) (branchLogFaceFieldMap K s z)
    rfl
  rw [normalizationCotangentPullback_toField]
  have hMap := (cotangentOfAlgHom_comp e.toAlgHom q).symm.trans
    ((congrArg cotangentOfAlgHom he).trans (cotangentOfAlgHom_comp a b))
  calc
    _ = cotangentOfAlgHom b (cotangentOfAlgHom a x) :=
      DFunLike.congr_fun hMap x
    _ = _ :=
      (congrArg (cotangentOfAlgHom b) (cotangentOfAlgebraMap_apply (A := B) (B := F K) x)).trans
        (cotangentOfAlgebraMap_apply (A := F K) (B := L K)
          (KaehlerDifferential.map K K B (F K) x))

end

end Uniruledness.AbelianCover
