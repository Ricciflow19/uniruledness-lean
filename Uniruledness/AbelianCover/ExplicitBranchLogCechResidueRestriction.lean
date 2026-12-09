import Uniruledness.AbelianCover.EquationLogCotangentResidueNaturality
import Uniruledness.AbelianCover.ExplicitBranchLogCechResidueTerms

/-!
# Naturality of the branch residue maps in the ordinary Cartier coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

section

variable {K A B L : Type u} [CommRing K] [CommRing A] [CommRing B] [IsDomain A] [IsDomain B] [Field L]
variable [Algebra K A] [Algebra K B] [Algebra K L] [Algebra A B] [Algebra A L] [Algebra B L]
variable [IsScalarTower K A B] [IsScalarTower K A L] [IsScalarTower K B L] [IsScalarTower A B L]
variable [IsFractionRing A L] [IsFractionRing B L] {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option backward.isDefEq.respectTransparency false in
private theorem equationLogCotangentResidue_restrict_eq
    (s : ι → A) (t : ι → B) (v : ι → Bˣ) (he : ∀ i, t i = (v i : B) * algebraMap A B (s i))
    (hs : ∀ i, s i ≠ 0) (hA : EquationLogCoefficientCriterion K A L s) (hB : EquationLogCoefficientCriterion K B L t)
    (x : equationLogCotangent K A L s) (y : equationLogCotangent K B L t) (hxy : y.val = x.val)
    (i : ι) (q : (A ⧸ Ideal.span {s i}) → (B ⧸ Ideal.span {t i}))
    (hq : ∀ a, q (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (algebraMap A B a)) :
    equationLogCotangentResidue K B L t hB y i = q (equationLogCotangentResidue K A L s hA x i) := by
  have ht : t = fun i => (v i : B) * algebraMap A B (s i) := funext he
  subst t
  have hy : y = equationLogCotangentRestriction K A B L s v hs x :=
    Subtype.ext (hxy.trans (equationLogCotangentRestriction_val K A B L s v hs x).symm)
  rw [hy, equationLogCotangentResidue_restrict K A B L s v hs hA hB]
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (equationLogCotangentResidue K A L s hA x i)
  rw [← ha, equationResidueRestriction_mk, hq]

end

variable (K : Type u) [Field K] [CharZero K]

local instance branchResidueRestrictionIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev L := (toricScheme K).functionField

local instance branchResidueRestrictionGround : Algebra K (L K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (L K)]

private theorem logFace_subset {J T : Finset MaximalChart} (h : J ⊆ T) :
    cechCommonRays T ⊆ cechCommonRays J := fun _ hx =>
  mem_cechCommonRays.mpr (fun i hi => mem_cechCommonRays.mp hx i (h hi))

private theorem faceChart_subset {J : Finset MaximalChart} {i : MaximalChart} (hi : i ∈ J) :
    cechCommonRays J ⊆ chartFacets i := fun _ hx => mem_cechCommonRays.mp hx i hi

set_option maxHeartbeats 6900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting a Cartier-twisted logarithmic form and taking its residue
agree with restricting its residue and changing the Cartier frame. -/
theorem branchLogCechTermResidue_restrict
    (U : Finset (Fin 4)) (d : InvariantDivisor) {J T : Finset MaximalChart} (h : J ⊆ T)
    (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T) (x : BranchLogCechTerm K U J i hi) (b : U) :
    branchLogCechTermResidue K U T j hj (branchLogCechRestriction K U d h i j hi hj x) b =
      Ideal.Quotient.mk _ (cechChangeFrame K d T j i hj (h hi) : ChartRing K (cechCommonRays T)) *
        toricSectionCechQuotientRes K (hBranchSection K b.val) h i j hi hj
          (branchLogCechTermResidue K U J i hi x b) := by
  let S := cechCommonFace J ⟨i, hi⟩
  let T' := cechCommonFace T ⟨j, hj⟩
  let A := ChartRing K S.val
  let B := ChartRing K T'.val
  letI : IsDomain A := chartRing_isDomain K S.val
  letI : IsDomain B := chartRing_isDomain K T'.val
  letI := branchLogFaceAlgebra K S
  letI := branchLogFaceAlgebra K T'
  letI := branchLogFaceScalarTower K S
  letI := branchLogFaceScalarTower K T'
  letI := branchLogFaceIsFractionRing K S
  letI := branchLogFaceIsFractionRing K T'
  let f := restrictCechFace K h
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun u => (f.commutes u).symm)
  letI : IsScalarTower A B (L K) := IsScalarTower.of_algebraMap_eq (fun u => by
    change branchLogFaceFieldMap K S u = branchLogFaceFieldMap K T' (f u)
    exact (RingHom.congr_fun (affineFaceFunctionFieldMap_restriction K T' S (logFace_subset h)) u).symm)
  let a := branchFaceEquations K S i (faceChart_subset hi) U
  let a' := branchFaceEquations K T' j (faceChart_subset hj) U
  let v := divisorTransition K (boundaryDivisor 5) (faceChart_subset hj) (faceChart_subset (h hi))
  let y := hBranchFaceLogRestriction K S T' (logFace_subset h) i j (faceChart_subset hi) (faceChart_subset hj) U x
  let r := hBranchFaceLogResidue K S i (faceChart_subset hi) U
  let r' := hBranchFaceLogResidue K T' j (faceChart_subset hj) U
  let q := toricSectionCechQuotientRes K (hBranchSection K b.val) h i j hi hj
  let c : B := (cechChangeFrame K d T j i hj (h hi)).val
  have he (b : U) : a' b = (v : B) * algebraMap A B (a b) := by
    have ha : algebraMap A B (a b) =
        restrictChartRing K (faceChart_subset (h hi)) (hBranchChartSections K i b.val) :=
      (AlgHom.congr_fun (restrictChartRing_comp K (faceChart_subset hi) (logFace_subset h))
        (hBranchChartSections K i b.val)).symm
    rw [ha]
    exact (congrFun (hBranchFaceSections_transition K j i T'
      (faceChart_subset hj) (faceChart_subset (h hi))) b.val).symm
  have hRes : r' y b = q (r x b) :=
    equationLogCotangentResidue_restrict_eq a a' (fun _ => v) he
      (fun z => hBranchOnFace_ne_zero K z.val i S (faceChart_subset hi))
      (hBranchFaceLogCoefficientCriterion K S i (faceChart_subset hi) U)
      (hBranchFaceLogCoefficientCriterion K T' j (faceChart_subset hj) U)
      x y rfl b q (fun u => toricSectionCechQuotientRes_mk K (hBranchSection K b.val) h i j hi hj u)
  change r' (c • y) b = Ideal.Quotient.mk _ c * q (r x b)
  rw [map_smul, Pi.smul_apply, hRes, Algebra.smul_def]
  rfl

end

end Uniruledness.AbelianCover
