import Uniruledness.AbelianCover.AffinePrincipalQuotientIdeal
import Uniruledness.AbelianCover.ClosedSubschemeIdealOpenRestriction
import Uniruledness.AbelianCover.PrincipalIdealFrameScalar
import Uniruledness.AppendixA.ToricLineBundles
import Uniruledness.AppendixA.BoundaryDivisors

/-!
# The affine ideal module frames of a toric boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K]

local instance rayIdealMaximalChartImmersion (i : MaximalChart) :
    IsOpenImmersion (maximalChartInclusion K i) := maximalChartInclusion_isOpenImmersion K i

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The local principal equations of a toric boundary give frames of its
actual defining ideal module on all maximal affine charts. -/
def toricRayIdealChartFrames (a : Fin 6) :
    MaximalChartFrames K (closedSubschemeIdealModule (rayBoundaryIdeal K a)) := by
  intro i
  let R := CommRingCat.of (ChartRing K (chartFacets i))
  let X := faceScheme K (chartFacets i)
  let f := maximalChartInclusion K i
  let I := rayBoundaryIdeal K a
  let J := I.comap f
  let b := rayBoundaryInclusion K a
  let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  let s : Γ(X, ⊤) := (Scheme.ΓSpecIso R).inv r
  letI : IsAffine X := inferInstanceAs (IsAffine (Spec R))
  letI : IsIntegral X := faceScheme_isIntegral K (chartFacets i)
  have hJ : J = (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {r})))).ker := by
    obtain ⟨e, he⟩ := rayBoundary_pullback_chart K a i
    change (pullback.fst f b).ker = _
    rw [← Scheme.Hom.ker_comp_of_isIso e.hom, he]
  have hIdeal : J.ideal ⟨⊤, isAffineOpen_top X⟩ = Ideal.span {s} := by
    rw [hJ]
    exact affinePrincipalQuotient_topIdeal R r
  have hNonzero : s ≠ 0 := by
    intro h
    have hr : r ≠ 0 := AddMonoidAlgebra.single_ne_zero.mpr one_ne_zero
    exact hr ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).inv).injective
      (by simpa only [map_zero] using h))
  exact closedSubschemeIdealModuleRestrictIso f I ≪≫
    (closedSubschemePrincipalIdealSectionIso J s hIdeal hNonzero).symm

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Inclusion into the structure module sends the chosen ideal frame
to the affine ray equation. -/
theorem toricRayIdealChartFrames_scalar (a : Fin 6) (i : MaximalChart) :
    let f := maximalChartInclusion K i
    let I := rayBoundaryIdeal K a
    let R := CommRingCat.of (ChartRing K (chartFacets i))
    let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
    structureModuleHomScalar (faceScheme K (chartFacets i))
      ((toricRayIdealChartFrames K a i).inv ≫
        (Scheme.Modules.restrictFunctor f).map (kernel.ι (pushforwardUnitMap I.subschemeι)) ≫
          (Scheme.Modules.restrictUnitIso f).hom) = (Scheme.ΓSpecIso R).inv r := by
  let X := faceScheme K (chartFacets i)
  let R := CommRingCat.of (ChartRing K (chartFacets i))
  letI : IsAffine X := inferInstanceAs (IsAffine (Spec R))
  letI : IsIntegral X := faceScheme_isIntegral K (chartFacets i)
  dsimp only
  simp only [toricRayIdealChartFrames, Iso.trans_inv, Iso.symm_inv, Category.assoc]
  rw [← closedSubschemeIdealModuleRestrictIso_hom_ι, Iso.inv_hom_id_assoc]
  exact closedSubschemePrincipalIdealSectionIso_scalar (X := X) _ _ _ _

end

end Uniruledness.AbelianCover
