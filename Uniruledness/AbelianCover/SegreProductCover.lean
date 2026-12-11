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

private def existingCover : (SegreSource R I J).OpenCover :=
  Scheme.Pullback.openCoverOfLeftRight (polynomialProjectiveOpenCover I R)
    (polynomialProjectiveOpenCover J R)
    (polynomialProjectiveStructureMap I R) (polynomialProjectiveStructureMap J R)

variable (i : I) (j : J)

private abbrev P := MvPolynomial (SegreProductVariables i j) R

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
      (projectiveCoordinateInclusion R i ≫ polynomialProjectiveStructureMap I R)
      (projectiveCoordinateInclusion R j ≫ polynomialProjectiveStructureMap J R) := by
  rw [projectiveCoordinateInclusion_comp_structureMap, projectiveCoordinateInclusion_comp_structureMap]
  exact mvPolynomial_sum_isPullback R (SegreLeftVariables i) (SegreRightVariables j)

private def chartIso :
    Spec (CommRingCat.of (P R i j)) ≅ (existingCover (I := I) (J := J) R).X (i, j) :=
  (chartIsPullback R i j).isoPullback

/-- The affine product chart, written as the spectrum of one polynomial ring. -/
def segreProductChartInclusion : Spec (CommRingCat.of (P R i j)) ⟶ SegreSource R I J :=
  (chartIso R i j).hom ≫ (existingCover R).f (i, j)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem segreProductChartInclusion_fst :
    segreProductChartInclusion R i j ≫ pullback.fst
      (polynomialProjectiveStructureMap I R) (polynomialProjectiveStructureMap J R) =
      segreProductChartFst R i j ≫ projectiveCoordinateInclusion R i := by
  let l := projectiveCoordinateInclusion R i
  let r := projectiveCoordinateInclusion R j
  let a := polynomialProjectiveStructureMap I R
  let b := polynomialProjectiveStructureMap J R
  change (chartIso R i j).hom ≫ pullback.map (l ≫ a) (r ≫ b) a b l r (𝟙 _) _ _ ≫
      pullback.fst a b = _
  rw [pullback.map_fst]
  exact (chartIsPullback R i j).isoPullback_hom_fst_assoc l

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
theorem segreProductChartInclusion_snd :
    segreProductChartInclusion R i j ≫ pullback.snd
      (polynomialProjectiveStructureMap I R) (polynomialProjectiveStructureMap J R) =
      segreProductChartSnd R i j ≫ projectiveCoordinateInclusion R j := by
  let l := projectiveCoordinateInclusion R i
  let r := projectiveCoordinateInclusion R j
  let a := polynomialProjectiveStructureMap I R
  let b := polynomialProjectiveStructureMap J R
  change (chartIso R i j).hom ≫ pullback.map (l ≫ a) (r ≫ b) a b l r (𝟙 _) _ _ ≫
      pullback.snd a b = _
  rw [pullback.map_snd]
  exact (chartIsPullback R i j).isoPullback_hom_snd_assoc r

set_option backward.isDefEq.respectTransparency false in
instance : IsOpenImmersion (segreProductChartInclusion R i j) := by
  let e := chartIso R i j
  let j' := (existingCover R).f (i, j)
  letI : IsIso e.hom := e.isIso_hom
  letI : IsOpenImmersion j' := (existingCover R).map_prop (i, j)
  exact IsOpenImmersion.comp e.hom j'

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
  let a := polynomialProjectiveStructureMap I R
  let b := polynomialProjectiveStructureMap J R
  let l := projectiveCoordinateInclusion R i
  let r := projectiveCoordinateInclusion R j
  let j' := segreProductChartInclusion R i j
  let U := pullback.fst a b ⁻¹ᵁ l.opensRange ⊓ pullback.snd a b ⁻¹ᵁ r.opensRange
  have hL : Set.range (U.ι ≫ pullback.fst a b) ⊆ Set.range l := by
    rintro x ⟨y, rfl⟩
    exact y.property.1
  have hR : Set.range (U.ι ≫ pullback.snd a b) ⊆ Set.range r := by
    rintro x ⟨y, rfl⟩
    exact y.property.2
  let d := IsOpenImmersion.lift l (U.ι ≫ pullback.fst a b) hL
  let e := IsOpenImmersion.lift r (U.ι ≫ pullback.snd a b) hR
  have hd : d ≫ l = U.ι ≫ pullback.fst a b := IsOpenImmersion.lift_fac _ _ _
  have he : e ≫ r = U.ι ≫ pullback.snd a b := IsOpenImmersion.lift_fac _ _ _
  have h : d ≫ l ≫ a = e ≫ r ≫ b := by
    rw [← Category.assoc d, hd, ← Category.assoc e, he]
    simp only [Category.assoc, pullback.condition]
  let H := chartIsPullback R i j
  let t := H.lift d e h
  have ht : t ≫ j' = U.ι := by
    apply pullback.hom_ext
    · rw [Category.assoc]
      change t ≫ segreProductChartInclusion R i j ≫ pullback.fst a b = _
      rw [segreProductChartInclusion_fst, ← Category.assoc, H.lift_fst]
      exact hd
    · rw [Category.assoc]
      change t ≫ segreProductChartInclusion R i j ≫ pullback.snd a b = _
      rw [segreProductChartInclusion_snd, ← Category.assoc, H.lift_snd]
      exact he
  change j'.opensRange = U
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change ((j' ≫ pullback.fst a b) y ∈ Set.range l) ∧ ((j' ≫ pullback.snd a b) y ∈ Set.range r)
    rw [show j' ≫ pullback.fst a b = segreProductChartFst R i j ≫ l from segreProductChartInclusion_fst R i j,
      show j' ≫ pullback.snd a b = segreProductChartSnd R i j ≫ r from segreProductChartInclusion_snd R i j]
    exact ⟨⟨segreProductChartFst R i j y, rfl⟩, ⟨segreProductChartSnd R i j y, rfl⟩⟩
  · intro hx
    refine ⟨t ⟨x, hx⟩, ?_⟩
    exact congrArg (fun m => m ⟨x, hx⟩) ht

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
    let O := existingCover (I := I) (J := J) R
    obtain ⟨p, y, hy⟩ := O.exists_eq x
    change I × J at p
    let e := chartIso R p.1 p.2
    refine ⟨p, e.inv y, ?_⟩
    have h : e.inv ≫ segreProductChartInclusion R p.1 p.2 = O.f p := e.inv_hom_id_assoc _
    exact (congrArg (fun f => f y) h).trans hy

end

end Uniruledness.AbelianCover
