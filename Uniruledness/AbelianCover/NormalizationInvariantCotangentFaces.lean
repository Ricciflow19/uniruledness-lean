import Uniruledness.AbelianCover.NormalizationFaceCharacterLogComparison
import Uniruledness.AbelianCover.NormalizationInvariantCotangentPullback
import Uniruledness.AbelianCover.ToricFaceCotangentPullbackGeneric

/-!
# Pullback identifies the base cotangent module with the invariant character
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance invariantFaceBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K
private abbrev p := fieldNormalizationMap (X K) (L K)

local instance invariantFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

local instance invariantFaceNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

local instance invariantFaceDomain (s : FanFace) : IsDomain (ChartRing K s.val) := chartRing_isDomain K s.val

local instance invariantFaceBaseGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance invariantFaceCoverGround : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (f K)

local instance (priority := 10000) invariantFaceGroundSMul : SMul K (L K) :=
  (invariantFaceCoverGround K).toSMul

local instance (priority := 10000) invariantFaceFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance invariantFaceGroundTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

private theorem invariantFace_isAffine (s : FanFace) : IsAffineOpen (toricFaceOpen K s) := by
  rw [toricFaceOpen, Scheme.Hom.image_top_eq_opensRange]
  letI : IsAffine (faceScheme K s.val) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartRing K s.val))))
  exact isAffineOpen_opensRange (toricFaceInclusion K s)

private theorem hBranchGenericCharacterFunction_zero (i : MaximalChart)
    {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) :
    hBranchGenericCharacterFunction K i hζ 0 = 1 := by
  change hBranchGenericFiberEquiv K i hζ 1 = 1
  exact map_one _

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem hBranchFaceLogModule_empty (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    letI := branchLogFaceAlgebra K s
    letI := branchLogFaceScalarTower K s
    hBranchFaceLogModule K s i hi ∅ =
      (KaehlerDifferential.map K K (ChartRing K s.val) (F K)).range := by
  let B := ChartRing K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  let r := fun b => equationDLog K B (F K) (branchFaceEquations K s i hi ∅ b)
  have hr : Set.range r = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨b, _⟩
    exact Finset.notMem_empty _ b.property
  change _ ⊔ Submodule.span B (Set.range r) = _
  rw [hr, Submodule.span_empty, sup_bot_eq]

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On each actual toric affine face, pullback of differentials
identifies the cotangent module of the base with the invariant character. -/
theorem normalizationInvariantCotangentPullback_face_bijective {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (i : MaximalChart) (s : FanFace) (hi : s.val ⊆ chartFacets i) :
    Function.Bijective ((normalizationInvariantCotangentPullback K hξ).app (op (toricFaceOpen K s))) := by
  let U := toricFaceOpen K s
  let B := ChartRing K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  letI : IsGalois (F K) (L K) := ⟨⟩
  letI : Smooth (p K ≫ f K) := hBranchToricKummerCover_smooth K hζ
  letI : Module.Free B Ω[B⁄K] := Module.Free.of_basis (toricFaceCotangentBasis K hi)
  let E := cotangentOfAlgEquiv (toricFaceSectionAlgEquiv K i s hi)
  let t := (normalizationInvariantCotangentPullback K hξ).app (op U)
  let C := normalizationCharacterRationalMap K hξ 0 U
  let q := KaehlerDifferential.map K K B (F K)
  let r := KaehlerDifferential.map K K (F K) (L K)
  have hC : Function.Injective C :=
    (normalizationCotangentRationalMap_injective K (X K) (L K) (f K) U (invariantFace_isAffine K s)).comp
      Subtype.val_injective
  have hR (x : Ω[B⁄K]) : C (t (E x)) = r (q x) :=
    toricFaceCotangentPullbackGeneric K i s hi x
  have hq : Function.Injective q := by
    letI : IsLocalizedModule (nonZeroDivisors B) q :=
      KaehlerDifferential.isLocalizedModule_map K B (F K) (nonZeroDivisors B)
    intro x y h
    obtain ⟨a, ha⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors B) q).mp h
    exact smul_right_injective Ω[B⁄K] (mem_nonZeroDivisors_iff_ne_zero.mp a.property)
      (by simpa only [Submonoid.smul_def] using ha)
  have hr : Function.Injective r :=
    rationalCotangentPullback_injective (L := L K) (toricFunctionFieldCotangentBasis K i)
  constructor
  · intro x y h
    obtain ⟨v, rfl⟩ := E.surjective x
    obtain ⟨w, rfl⟩ := E.surjective y
    exact congrArg E (hq (hr ((hR v).symm.trans ((congrArg C h).trans (hR w)))))
  · intro y
    obtain ⟨ω, hω, he⟩ := (normalizationFaceCharacterRationalMap_log_iff K i s hi hξ 0 (C y)).mp ⟨y, rfl⟩
    rw [branchCharacterLogSupport_zero, hBranchFaceLogModule_empty] at hω
    obtain ⟨x, rfl⟩ := hω
    refine ⟨E x, hC ((hR x).trans ?_)⟩
    simpa only [hBranchGenericCharacterFunction_zero, one_smul] using he

end

end Uniruledness.AbelianCover
