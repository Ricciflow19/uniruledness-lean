import Uniruledness.AbelianCover.AffineQuotientBaseChange
import Uniruledness.AppendixA.BoundaryDivisors

/-!
# The equation of a toric boundary after affine base change
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA

universe u

set_option maxHeartbeats 3700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Over a toric maximal chart, after any affine base change, the
boundary pullback is the quotient by the image of the ray equation. -/
theorem toricBoundaryAffinePullback_quotient (K : Type u) [Field K]
    (i : MaximalChart) (a : Fin 6) {B : CommRingCat.{u}}
    (g : CommRingCat.of (ChartRing K (chartFacets i)) ⟶ B) :
    let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
    let I := Ideal.span ({r} : Set (ChartRing K (chartFacets i)))
    let f := maximalChartInclusion K i
    let b := rayBoundaryInclusion K a
    ∃ e : Spec (CommRingCat.of (B ⧸ I.map g.hom)) ≅ pullback (Spec.map g ≫ f) b,
      e.hom ≫ pullback.fst _ _ =
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map g.hom))) := by
  let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
  let I := Ideal.span ({r} : Set (ChartRing K (chartFacets i)))
  let f := maximalChartInclusion K i
  let b := rayBoundaryInclusion K a
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  obtain ⟨e, he⟩ := rayBoundary_pullback_chart K a i
  have hBottom : IsPullback q (e.inv ≫ pullback.snd f b) f b :=
    (IsPullback.of_hasPullback f b).of_iso e (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simpa using he) (by simp) (by simp) (by simp)
  let h := (IsPullback.of_hasPullback (Spec.map g) q).paste_vert hBottom
  let u := affineQuotientPullbackIso g I
  refine ⟨u ≪≫ h.isoPullback, ?_⟩
  change u.hom ≫ h.isoPullback.hom ≫ pullback.fst _ _ = _
  rw [h.isoPullback_hom_fst]
  exact affineQuotientPullbackIso_hom_fst g I

/-- The extended ideal on this affine chart has one generator, the
image of the ray equation. -/
theorem toricBoundaryAffinePullback_ideal (K : Type u) [Field K]
    (i : MaximalChart) (a : Fin 6) {B : CommRingCat.{u}}
    (g : CommRingCat.of (ChartRing K (chartFacets i)) ⟶ B) :
    let r := rayEquation K (Finset.Subset.rfl : chartFacets i ⊆ _) a
    (Ideal.span ({r} : Set (ChartRing K (chartFacets i)))).map g.hom =
      Ideal.span ({g r} : Set B) := by
  dsimp only
  rw [Ideal.map_span, Set.image_singleton] <;> rfl

end Uniruledness.AbelianCover
