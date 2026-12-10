import Uniruledness.AbelianCover.ExplicitBranchFaceCharacterLattice
import Uniruledness.AbelianCover.ExplicitBranchCharacterLogCechHOne
import Uniruledness.AbelianCover.NormalizationCharacterRationalImage

/-!
# The actual normalization character on an affine face is logarithmic
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance faceLogComparisonIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField
private abbrev L := KummerField (hBranchRatio K)
private abbrev f := toricStructureMap K

local instance faceLogComparisonBaseAlgebra : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)]

local instance faceLogComparisonCoverAlgebra : Algebra K (L K) :=
  normalizationFieldGroundAlgebra K (X K) (L K) (f K)

local instance (priority := 10000) faceLogComparisonGroundSMul : SMul K (L K) :=
  (faceLogComparisonCoverAlgebra K).toSMul

local instance (priority := 10000) faceLogComparisonFieldSMul : SMul (F K) (L K) :=
  (inferInstance : Algebra (F K) (L K)).toSMul

local instance faceLogComparisonCoverTower : IsScalarTower K (F K) (L K) :=
  IsScalarTower.of_algebraMap_eq' (R := K) (S := F K) (A := L K)
    (normalizationFieldGroundHom_explicitKummer K)

local instance faceLogComparisonNonempty (s : FanFace) : Nonempty (toricFaceOpen K s) := by
  letI : IsIntegral (faceScheme K s.val) := faceScheme_isIntegral K s.val
  obtain ⟨x⟩ : Nonempty (faceScheme K s.val) := inferInstance
  exact ⟨⟨toricFaceInclusion K s x, ⟨x, trivial, rfl⟩⟩⟩

local instance faceLogComparisonDomain (s : FanFace) : IsDomain (ChartRing K s.val) := chartRing_isDomain K s.val

attribute [local instance] branchAlgebraGround branchAlgebraGround_tower

private theorem faceLogComparison_isAffine (s : FanFace) : IsAffineOpen (toricFaceOpen K s) := by
  rw [toricFaceOpen, Scheme.Hom.image_top_eq_opensRange]
  letI : IsOpenImmersion (toricFaceInclusion K s) := toricFaceInclusion_isOpenImmersion K s
  letI : IsAffine (faceScheme K s.val) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (ChartRing K s.val))))
  exact isAffineOpen_opensRange (toricFaceInclusion K s)

set_option maxHeartbeats 5700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem faceLogSupport_eq (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) (a : CoverCharacter) :
    letI := branchLogFaceAlgebra K s
    letI := branchLogFaceScalarTower K s
    letI := branchLogFaceIsFractionRing K s
    equationLogCotangent K (ChartRing K s.val) (F K)
      (fun j : {j : Fin 4 // branchResidue a j ≠ 0} => (restrictChartRing K hi ∘ hBranchChartSections K i) j.val) =
    hBranchFaceLogModule K s i hi (branchCharacterLogSupport a) := by
  let B := ChartRing K s.val
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  let b := restrictChartRing K hi ∘ hBranchChartSections K i
  have hRange : Set.range (fun j : {j : Fin 4 // branchResidue a j ≠ 0} => equationDLog K B (F K) (b j.val)) =
      Set.range (fun j : branchCharacterLogSupport a => equationDLog K B (F K)
        (branchFaceEquations K s i hi (branchCharacterLogSupport a) j)) := by
    ext z
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.property⟩⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨j.val, (Finset.mem_filter.mp j.property).2⟩, rfl⟩
  exact congrArg (fun T : Set Ω[F K⁄K] => (KaehlerDifferential.map K K B (F K)).range ⊔ Submodule.span B T)
    hRange

set_option maxHeartbeats 7400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem normalizationRegularFaceRationalMap_mem_iff (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ζ : F K} (hζ : IsPrimitiveRoot ζ 3) (x : Ω[L K⁄K]) :
    letI := hBranchFaceCoverFieldAlgebra K s
    letI : SMul (ChartRing K s.val) (L K) := (hBranchFaceCoverFieldAlgebra K s).toSMul
    letI := hBranchFaceGroundCoverTower K s
    x ∈ (normalizationCotangentRationalMap K (X K) (L K) (f K) (toricFaceOpen K s)).range ↔
      x ∈ branchRegularRationalLattice (restrictChartRing K hi ∘ hBranchChartSections K i)
        (normalizationFaceBranchAlgHom K i s hi hζ) (normalizationFaceBranchAlgHom_coeff K i s hi hζ) := by
  letI := hBranchFaceCoverFieldAlgebra K s
  letI : SMul (ChartRing K s.val) (L K) := (hBranchFaceCoverFieldAlgebra K s).toSMul
  letI := hBranchFaceGroundCoverTower K s
  rw [branchRegularRationalLattice_mem_iff]
  let e := cotangentOfAlgEquiv (normalizationFaceSectionAlgEquiv K i s hi hζ)
  let q := cotangentOfAlgHom (normalizationFaceBranchAlgHom K i s hi hζ)
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨e z, normalizationFaceCotangentCoordinates_rational K i s hi hζ z⟩
  · rintro ⟨z, rfl⟩
    refine ⟨e.symm z, ?_⟩
    have h := normalizationFaceCotangentCoordinates_rational K i s hi hζ (e.symm z)
    change q (e (e.symm z)) = _ at h
    rw [LinearEquiv.apply_symm_apply] at h
    exact h.symm

set_option maxHeartbeats 9400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular character image from the actual face sections consists
exactly of the chart character multiplier times the logarithmic forms. -/
theorem normalizationFaceCharacterRationalMap_log_iff (i : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (a : CoverCharacter)
    (x : Ω[L K⁄K]) :
    let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
    x ∈ (normalizationCharacterRationalMap K hξ a (toricFaceOpen K s)).range ↔
      ∃ ω ∈ hBranchFaceLogModule K s i hi (branchCharacterLogSupport a),
        hBranchGenericCharacterFunction K i hζ a • KaehlerDifferential.map K K (F K) (L K) ω = x := by
  let B := ChartRing K s.val
  letI := branchLogFaceAlgebra K s
  letI := hBranchFaceCoverFieldAlgebra K s
  letI : SMul B (L K) := (hBranchFaceCoverFieldAlgebra K s).toSMul
  letI : IsScalarTower B (F K) (L K) :=
    IsScalarTower.of_algebraMap_eq (R := B) (S := F K) (A := L K) (fun _ => rfl)
  letI := hBranchFaceGroundCoverTower K s
  let hζ := hξ.map_of_injective (hBranchGroundFieldMap K).injective
  rw [normalizationCharacterRationalMap_mem_iff K hξ a _ (faceLogComparison_isAffine K s),
    normalizationRegularFaceRationalMap_mem_iff K i s hi hζ]
  have h := hBranchFaceCharacterRationalLattice K i s hi hξ a
  have he := SetLike.ext_iff.mp h x
  exact he.trans (by rw [faceLogSupport_eq K i s hi a]; rfl)

end

end Uniruledness.AbelianCover
