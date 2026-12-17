import Uniruledness.AbelianCover.ToricBoundaryResidueRings

/-!
# The geometric toric boundary charts in residue coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

variable (K : Type u) [CommRing K] [IsDomain K]

set_option backward.isDefEq.respectTransparency false in
/-- The actual boundary in each containing maximal affine chart is the
spectrum of its weight-zero character algebra, with projection given by
the residue homomorphism. -/
theorem rayBoundary_has_residueSpecChart (a : Fin 6) (i : MaximalChart) (ha : a ∈ chartFacets i) :
    let f := maximalChartInclusion K i
    let g := rayBoundaryInclusion K a
    ∃ e : pullback f g ≅ Spec (CommRingCat.of (BoundaryFaceRing K (chartFacets i) a)),
      pullback.fst f g =
        e.hom ≫ Spec.map (CommRingCat.ofHom (boundaryResidueMap K ha).toRingHom) := by
  let f := maximalChartInclusion K i
  let g := rayBoundaryInclusion K a
  let A := ChartRing K (chartFacets i)
  let I : Ideal A := Ideal.span
    {rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a}
  let E := boundaryFaceRingQuotientEquiv K (Finset.Subset.rfl : chartFacets i ⊆ _) ha
  obtain ⟨e, he⟩ := rayBoundary_pullback_chart K a i
  let q := CommRingCat.ofHom (boundaryResidueMap K ha).toRingHom
  let p := CommRingCat.ofHom E.symm.toRingHom
  let e' := Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.symm.op
  have hq : q ≫ p = CommRingCat.ofHom (Ideal.Quotient.mk I) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change E.symm (boundaryResidueMap K ha x) = Ideal.Quotient.mk I x
    apply E.injective
    rw [E.apply_symm_apply]
    exact (boundaryFaceRingQuotientEquiv_mk K Finset.Subset.rfl ha x).symm
  refine ⟨e ≪≫ e', ?_⟩
  change pullback.fst f g = (e.hom ≫ Spec.map p) ≫ Spec.map q
  rw [Category.assoc, ← Spec.map_comp, hq]
  exact he

end Uniruledness.AbelianCover
