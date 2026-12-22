import Uniruledness.AbelianCover.BranchPolynomialResidueCriterion
import Uniruledness.AbelianCover.EquationLogCotangentCriterionLocalization
import Uniruledness.AbelianCover.ExplicitBranchLogCotangentLocalization

/-!
# The actual logarithmic residue sequences on all affine toric intersections
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry KaehlerDifferential Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchFaceResidueBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev P := MvPolynomial (Fin 3) K
private abbrev L := (toricScheme K).functionField

local instance branchFaceResidueGroundAlgebra : Algebra K (L K) := (hBranchGroundFieldMap K).toAlgebra

local instance branchFaceResidueDomain (s : FanFace) : IsDomain (ChartRing K s.val) :=
  chartRing_isDomain K s.val

variable [CharZero (L K)]

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The branch residue coefficients are well-defined in every
affine face ring, by localization from a maximal polynomial chart. -/
theorem hBranchFaceLogCoefficientCriterion (s : FanFace) (i : MaximalChart) (hs : s.val ⊆ chartFacets i)
    (U : Finset (Fin 4)) :
    letI := branchLogFaceAlgebra K s
    letI := branchLogFaceScalarTower K s
    letI := branchLogFaceIsFractionRing K s
    EquationLogCoefficientCriterion K (ChartRing K s.val) (L K) (branchFaceEquations K s i hs U) := by
  let A := ChartRing K (chartFacets i)
  let C := ChartRing K s.val
  let t := maximalFace i
  let e := maximalChartRingEquiv K i
  let f := restrictChartRing K hs
  let g := f.comp e.symm.toAlgHom
  letI : Algebra A C := f.toRingHom.toAlgebra
  letI : Algebra (P K) C := g.toRingHom.toAlgebra
  letI := branchLogFaceAlgebra K t
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K t
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K t
  letI := branchLogFaceIsFractionRing K s
  letI : Algebra (P K) (L K) := ((branchLogFaceFieldMap K t).comp e.symm.toRingHom).toAlgebra
  letI : IsScalarTower K (P K) C := IsScalarTower.of_algebraMap_eq (fun x => (g.commutes x).symm)
  letI : IsScalarTower K (P K) (L K) := IsScalarTower.of_algebraMap_eq (fun x => by
    change hBranchGroundFieldMap K x = branchLogFaceFieldMap K t (e.symm (algebraMap K (P K) x))
    rw [e.symm.commutes]
    exact (hBranchFaceFunctionFieldMap_constant K t x).symm)
  letI : IsScalarTower (P K) C (L K) := IsScalarTower.of_algebraMap_eq (fun x => by
    change branchLogFaceFieldMap K t (e.symm x) = branchLogFaceFieldMap K s (f (e.symm x))
    exact (RingHom.congr_fun (affineFaceFunctionFieldMap_restriction K s t hs) (e.symm x)).symm)
  letI : IsFractionRing (P K) (L K) := IsFractionRing.of_ringEquiv_left e.symm.toRingEquiv (fun _ => rfl)
  let M := Submonoid.powers (faceMonomial K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) s.val)
  let N := M.comap e.symm.toMonoidHom
  letI : IsLocalization M C := faceIsLocalization K (Finset.Subset.rfl : chartFacets i ⊆ chartFacets i) hs
  letI : IsLocalization N C := IsLocalization.of_ringEquiv_left e.symm.toRingEquiv
    (Submonoid.map_comap_eq_of_surjective e.symm.surjective M) (fun _ => rfl)
  let q (b : U) := hBranchPolynomialSection K i b.val
  have hq : algebraMap (P K) C ∘ q = branchFaceEquations K s i hs U := by
    funext b
    change f (e.symm (e (hBranchChartSections K i b.val))) = f (hBranchChartSections K i b.val)
    rw [e.symm_apply_apply]
  rw [← hq]
  exact equationLogCoefficientCriterion_localization K (P K) C (L K) q N (branchPolynomialCriterion K i U)

/-- The residue map on the logarithmic module in a face chart. -/
def hBranchFaceLogResidue (s : FanFace) (i : MaximalChart) (hs : s.val ⊆ chartFacets i)
    (U : Finset (Fin 4)) :
    letI := branchLogFaceAlgebra K s
    let A := ChartRing K s.val
    hBranchFaceLogModule K s i hs U →ₗ[A] (∀ b, A ⧸ Ideal.span {branchFaceEquations K s i hs U b}) := by
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  exact equationLogCotangentResidue K _ _ _ (hBranchFaceLogCoefficientCriterion K s i hs U)

theorem hBranchFaceLogResidue_surjective (s : FanFace) (i : MaximalChart) (hs : s.val ⊆ chartFacets i)
    (U : Finset (Fin 4)) : Function.Surjective (hBranchFaceLogResidue K s i hs U) := by
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  exact equationLogCotangentResidue_surjective K _ _ _ (hBranchFaceLogCoefficientCriterion K s i hs U)

theorem hBranchFaceLogResidue_exact (s : FanFace) (i : MaximalChart) (hs : s.val ⊆ chartFacets i)
    (U : Finset (Fin 4)) :
    letI := branchLogFaceAlgebra K s
    letI := branchLogFaceScalarTower K s
    letI := branchLogFaceIsFractionRing K s
    Function.Exact (equationLogCotangentRegular K _ (L K) (branchFaceEquations K s i hs U))
      (hBranchFaceLogResidue K s i hs U) := by
  letI := branchLogFaceAlgebra K s
  letI := branchLogFaceScalarTower K s
  letI := branchLogFaceIsFractionRing K s
  exact equationLogCotangentResidue_exact K _ _ _ (hBranchFaceLogCoefficientCriterion K s i hs U)
    (fun b => hBranchOnFace_ne_zero K b.val i s hs)

end

end Uniruledness.AbelianCover
