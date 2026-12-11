import Mathlib.AlgebraicGeometry.PullbackCarrier
import Uniruledness.AbelianCover.SegreAffineChart
import Uniruledness.AppendixA.ProjectiveCoordinateChart

/-!
# Standard affine products covering the source of the Segre morphism
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable {I J : Type u} [DecidableEq I] [DecidableEq J]
variable (R : Type u) [CommRing R]

/-- The product of the two projective spaces over the coefficient scheme. -/
abbrev SegreSource (I J : Type u) :=
  pullback (polynomialProjectiveStructureMap I R) (polynomialProjectiveStructureMap J R)

variable (i : I) (j : J)

private abbrev P := MvPolynomial (SegreProductVariables i j) R
private abbrev l := projectiveCoordinateInclusion R i
private abbrev r := projectiveCoordinateInclusion R j
private abbrev a := polynomialProjectiveStructureMap I R
private abbrev b := polynomialProjectiveStructureMap J R

/-- The projection to the first standard affine chart in polynomial coordinates. -/
def segreProductChartFst :
    Spec (CommRingCat.of (P R i j)) ⟶ Spec (CommRingCat.of (MvPolynomial (SegreLeftVariables i) R)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl :
    MvPolynomial (SegreLeftVariables i) R →ₐ[R] P R i j).toRingHom)

/-- The projection to the second standard affine chart in polynomial coordinates. -/
def segreProductChartSnd :
    Spec (CommRingCat.of (P R i j)) ⟶ Spec (CommRingCat.of (MvPolynomial (SegreRightVariables j) R)) :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr :
    MvPolynomial (SegreRightVariables j) R →ₐ[R] P R i j).toRingHom)

private theorem chartIsPullback :
    IsPullback (segreProductChartFst R i j) (segreProductChartSnd R i j)
      (l R i ≫ a (I := I) R) (r R j ≫ b (J := J) R) := by
  change IsPullback _ _ (projectiveCoordinateInclusion R i ≫ polynomialProjectiveStructureMap I R)
    (projectiveCoordinateInclusion R j ≫ polynomialProjectiveStructureMap J R)
  rw [projectiveCoordinateInclusion_comp_structureMap, projectiveCoordinateInclusion_comp_structureMap]
  exact mvPolynomial_sum_isPullback R (SegreLeftVariables i) (SegreRightVariables j)

private def chartIso :
    Spec (CommRingCat.of (P R i j)) ≅ pullback (l R i ≫ a (I := I) R) (r R j ≫ b (J := J) R) :=
  (chartIsPullback R i j).isoPullback

private def chartMap :
    pullback (l R i ≫ a (I := I) R) (r R j ≫ b (J := J) R) ⟶ SegreSource R I J :=
  pullback.map (l R i ≫ a (I := I) R) (r R j ≫ b (J := J) R) (a (I := I) R) (b (J := J) R) (l R i) (r R j)
    (𝟙 _) (Category.comp_id _) (Category.comp_id _)

private instance chartMap_isOpenImmersion : IsOpenImmersion (chartMap R i j) := by
  unfold chartMap
  infer_instance

/-- The affine product chart, written as the spectrum of one polynomial ring. -/
def segreProductChartInclusion : Spec (CommRingCat.of (P R i j)) ⟶ SegreSource R I J :=
  (chartIso R i j).hom ≫ chartMap R i j

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem segreProductChartInclusion_fst :
    segreProductChartInclusion R i j ≫ pullback.fst
      (polynomialProjectiveStructureMap I R) (polynomialProjectiveStructureMap J R) =
      segreProductChartFst R i j ≫ projectiveCoordinateInclusion R i := by
  have hm : chartMap R i j ≫ pullback.fst (a (I := I) R) (b (J := J) R) =
      pullback.fst (l R i ≫ a (I := I) R) (r R j ≫ b (J := J) R) ≫ l R i := by
    simp only [chartMap, pullback.lift_fst]
  rw [segreProductChartInclusion, Category.assoc, hm, ← Category.assoc, chartIso,
    (chartIsPullback R i j).isoPullback_hom_fst]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem segreProductChartInclusion_snd :
    segreProductChartInclusion R i j ≫ pullback.snd
      (polynomialProjectiveStructureMap I R) (polynomialProjectiveStructureMap J R) =
      segreProductChartSnd R i j ≫ projectiveCoordinateInclusion R j := by
  have hm : chartMap R i j ≫ pullback.snd (a (I := I) R) (b (J := J) R) =
      pullback.snd (l R i ≫ a (I := I) R) (r R j ≫ b (J := J) R) ≫ r R j := by
    simp only [chartMap, pullback.lift_snd]
  rw [segreProductChartInclusion, Category.assoc, hm, ← Category.assoc, chartIso,
    (chartIsPullback R i j).isoPullback_hom_snd]

set_option backward.isDefEq.respectTransparency false in
instance : IsOpenImmersion (segreProductChartInclusion R i j) := by
  let e := chartIso R i j
  letI : IsIso e.hom := e.isIso_hom
  exact IsOpenImmersion.comp e.hom (chartMap R i j)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine product chart is the intersection of the inverse images
of the two standard opens under the product projections. -/
theorem segreProductChartInclusion_opensRange :
    (segreProductChartInclusion R i j).opensRange =
      pullback.fst (polynomialProjectiveStructureMap I R) (polynomialProjectiveStructureMap J R) ⁻¹ᵁ
          (projectiveCoordinateInclusion R i).opensRange ⊓
        pullback.snd (polynomialProjectiveStructureMap I R) (polynomialProjectiveStructureMap J R) ⁻¹ᵁ
          (projectiveCoordinateInclusion R j).opensRange := by
  let e := chartIso R i j
  letI : IsIso e.hom := e.isIso_hom
  letI : IsOpenImmersion (e.hom ≫ chartMap R i j) := IsOpenImmersion.comp _ _
  change (e.hom ≫ chartMap R i j).opensRange = _
  rw [Scheme.Hom.opensRange_comp_of_isIso]
  apply TopologicalSpace.Opens.ext
  exact Scheme.Pullback.range_map (l R i ≫ a (I := I) R) (r R j ≫ b (J := J) R) (a (I := I) R) (b (J := J) R) (l R i) (r R j)
    (𝟙 _) (Category.comp_id _) (Category.comp_id _)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The polynomial affine products form an open cover of the actual projective product. -/
def segreProductOpenCover (I J : Type u) [DecidableEq I] [DecidableEq J] :
    (SegreSource R I J).OpenCover where
  I₀ := I × J
  X p := Spec (CommRingCat.of (P R p.1 p.2))
  f p := segreProductChartInclusion R p.1 p.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨fun x => ?_, fun p => inferInstance⟩
    let O := Scheme.Pullback.openCoverOfLeftRight (polynomialProjectiveOpenCover I R)
      (polynomialProjectiveOpenCover J R) (a (I := I) R) (b (J := J) R)
    obtain ⟨p, y, hy⟩ := O.exists_eq x
    change I × J at p
    let e := chartIso R p.1 p.2
    refine ⟨p, e.inv y, ?_⟩
    have h : e.inv ≫ segreProductChartInclusion R p.1 p.2 = O.f p := by
      change e.inv ≫ e.hom ≫ chartMap R p.1 p.2 = O.f p
      rw [e.inv_hom_id_assoc]
      rfl
    exact (congrArg (fun f => f y) h).trans hy

end

end Uniruledness.AbelianCover
