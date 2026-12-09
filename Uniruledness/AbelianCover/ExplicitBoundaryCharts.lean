import Uniruledness.AbelianCover.ExplicitBranchBoundarySplitting
import Uniruledness.AppendixA.BoundaryDivisors

/-!
# Quotient coordinates on the actual ray-zero boundary
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]

set_option backward.isDefEq.respectTransparency false in
/-- The polynomial quotient on a chart meeting A represents the actual
pullback of the reduced ray-zero subscheme to that chart. -/
theorem hBranchBoundaryChart_quotient (i : MaximalChart) (j : Fin 3) (hj : chartFacet i j = 0) :
    let f := maximalChartInclusion K i
    let a := rayBoundaryInclusion K 0
    ∃ e : Spec (CommRingCat.of (hBranchBoundaryQuotient K j)) ≅ pullback f a,
      e.hom ≫ pullback.fst f a = Spec.map (CommRingCat.ofHom (hBranchBoundaryRestriction K i j)) := by
  let f := maximalChartInclusion K i
  let a := rayBoundaryInclusion K 0
  let I := Ideal.span {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) (0 : Fin 6)}
  let J := Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 3) K)}
  let E := (maximalChartRingEquiv K i).toRingEquiv
  have hIJ : J = I.map E.toRingHom := by
    rw [← hj]
    exact (rayEquation_span_map_coordinates K i j).symm
  let b := Ideal.quotientEquiv I J E hIJ
  let v := Scheme.Spec.mapIso b.toCommRingCatIso.op
  obtain ⟨e, he⟩ := rayBoundary_pullback_chart K 0 i
  refine ⟨v ≪≫ e.symm, ?_⟩
  change v.hom ≫ e.inv ≫ pullback.fst f a = _
  rw [he, Iso.inv_hom_id_assoc]
  rw [show v.hom = Spec.map (CommRingCat.ofHom b.toRingHom) from rfl, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  ext x
  exact Ideal.quotientEquiv_mk I J E hIJ x

end Uniruledness.AbelianCover
