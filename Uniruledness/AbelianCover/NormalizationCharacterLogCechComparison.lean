import Uniruledness.AbelianCover.NormalizationCharacterLogCechOfRanges
import Uniruledness.AbelianCover.NormalizationFaceCharacterLogComparison

/-!
# The normalization character Čech complex and the logarithmic model
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance characterLogComparisonIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance characterLogComparisonBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance characterLogComparisonCoverAlgebra : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (f K)

local instance (priority := 10000) characterLogComparisonGroundSMul : SMul K (L K) :=
  (characterLogComparisonCoverAlgebra K).toSMul

local instance (priority := 10000) characterLogComparisonFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance characterLogComparisonCoverTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

local instance characterLogComparisonNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

private theorem normalizationCharacterRationalMap_range_congr {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) {U V : (X K).Opens} [Nonempty U] [Nonempty V] (h : U = V) :
    (normalizationCharacterRationalMap K hξ a U).range = (normalizationCharacterRationalMap K hξ a V).range := by
  subst V
  rfl

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual regular character on a finite affine intersection and
the logarithmic term have the same image in the common rational space. -/
theorem normalizationCharacterCechLog_range_eq {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (a : CoverCharacter) (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
    (normalizationCharacterCechRationalMap K hξ a J ⟨i, hi⟩).range =
      ((normalizationCommonCharacterCotangentMap K
        (hξ.map_of_injective (hBranchGroundFieldMap K).injective) a).comp
        (branchLogCechToField K (branchCharacterLogSupport a) (branchCharacterDivisor a) J i hi)).range := by
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  let hJ : J.Nonempty := ⟨i, hi⟩
  let s := cechCommonFace J hJ
  let hs : s.val ⊆ chartFacets i := fun _ hx => mem_cechCommonRays.mp hx i hi
  let V := J.inf (toricCechChartOpen K)
  have hV : toricFaceOpen K s = V := cechFaceOpen_eq K J hJ
  letI : Nonempty V := hV ▸ (inferInstance : Nonempty (toricFaceOpen K s))
  let b := branchCharacterLogSupport a
  let d := branchCharacterDivisor a
  let p := normalizationCommonCharacterCotangentMap K hζ a
  let q := branchLogCechToField K b d J i hi
  change (normalizationCharacterRationalMap K hξ a V).range = (p.comp q).range
  rw [normalizationCharacterRationalMap_range_congr K hξ a hV.symm]
  ext x
  refine (normalizationFaceCharacterRationalMap_log_iff K i s hs hξ a x).trans ?_
  constructor
  · rintro ⟨ω, hω, eω⟩
    refine ⟨⟨ω, hω⟩, ?_⟩
    change p ((toricFunctionFieldCartierFrame K d i : F K) • ω) = x
    rw [normalizationCommonCharacterCotangentMap_frame K hζ a i]
    exact eω
  · rintro ⟨ω, rfl⟩
    refine ⟨ω.val, ω.property, ?_⟩
    change _ = p ((toricFunctionFieldCartierFrame K d i : F K) • ω.val)
    rw [normalizationCommonCharacterCotangentMap_frame K hζ a i]

/-- Each actual cotangent character of the normalization has the
first Čech cohomology of its explicit logarithmic complex. -/
def normalizationCharacterLogCechHOneEquiv {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter) :
    ModulePresheafCechHOne (normalizationCotangentCharacterPresheaf K hξ a) (toricCechChartOpen K) ≃ₗ[K]
      BranchLogCechHOne K (branchCharacterLogSupport a) (branchCharacterDivisor a) :=
  normalizationCharacterLogCechHOneOfRanges K hξ a (normalizationCharacterCechLog_range_eq K hξ a)

end

end Uniruledness.AbelianCover
