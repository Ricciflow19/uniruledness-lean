import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Uniruledness.AbelianCover.AffinePolynomialBaseChange

/-!
# The affine charts of the Segre map
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

noncomputable section

universe u

variable {I J : Type u} [DecidableEq I] [DecidableEq J]
variable (R : Type u) [CommRing R] (i : I) (j : J)

abbrev SegreLeftVariables := {a : I // a ≠ i}
abbrev SegreRightVariables := {b : J // b ≠ j}
abbrev SegreProductVariables := SegreLeftVariables i ⊕ SegreRightVariables j
abbrev SegreTargetVariables := {p : I × J // p ≠ (i, j)}

private abbrev P := MvPolynomial (SegreProductVariables i j) R
private abbrev Q := MvPolynomial (SegreTargetVariables i j) R

/-- The left factor's normalized coordinates, with value one at the
chart's chosen index. -/
def segreLeftCoordinate (a : I) : P R i j :=
  if h : a = i then 1 else MvPolynomial.X (Sum.inl ⟨a, h⟩)

/-- The right factor's normalized coordinates, with value one at the
chart's chosen index. -/
def segreRightCoordinate (b : J) : P R i j :=
  if h : b = j then 1 else MvPolynomial.X (Sum.inr ⟨b, h⟩)

/-- The polynomial map on the chart indexed by the chosen coordinate
in each factor. -/
def segreAffineChartMap : Q R i j →ₐ[R] P R i j :=
  MvPolynomial.aeval fun p => segreLeftCoordinate R i j p.val.1 * segreRightCoordinate R i j p.val.2

theorem segreAffineChartMap_X (p : SegreTargetVariables i j) :
    segreAffineChartMap R i j (MvPolynomial.X p) =
      segreLeftCoordinate R i j p.val.1 * segreRightCoordinate R i j p.val.2 :=
  MvPolynomial.aeval_X _ _

private def liftSegreVariable : SegreProductVariables i j → SegreTargetVariables i j
  | Sum.inl a => ⟨(a.val, j), fun h => a.property (congrArg Prod.fst h)⟩
  | Sum.inr b => ⟨(i, b.val), fun h => b.property (congrArg Prod.snd h)⟩

/-- The Segre map is a closed immersion on each product of standard
affine charts. The source coordinate variables come from the target
coordinates in the chosen row and column. -/
theorem segreAffineChartMap_surjective : Function.Surjective (segreAffineChartMap R i j) := by
  let e := MvPolynomial.rename (R := R) (liftSegreVariable i j)
  have h : (segreAffineChartMap R i j).comp e = AlgHom.id R (P R i j) := by
    apply MvPolynomial.algHom_ext
    intro v
    change segreAffineChartMap R i j (MvPolynomial.rename (liftSegreVariable i j) (MvPolynomial.X v)) = _
    rw [MvPolynomial.rename_X, segreAffineChartMap_X]
    cases v with
    | inl a => simp [liftSegreVariable, segreLeftCoordinate, segreRightCoordinate, a.property]
    | inr b => simp [liftSegreVariable, segreLeftCoordinate, segreRightCoordinate, b.property]
  exact Function.RightInverse.surjective (show Function.RightInverse e (segreAffineChartMap R i j) from
    DFunLike.congr_fun h)

theorem segreAffineChart_isClosedImmersion :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (segreAffineChartMap R i j).toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ (segreAffineChartMap_surjective R i j)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The spectrum of the polynomial ring in the two disjoint sets of
variables represents the product of the corresponding affine spaces. -/
theorem mvPolynomial_sum_isPullback (A B : Type u) :
    IsPullback
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl : MvPolynomial A R →ₐ[R] MvPolynomial (A ⊕ B) R).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr : MvPolynomial B R →ₐ[R] MvPolynomial (A ⊕ B) R).toRingHom))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial A R)))
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial B R))) := by
  let f := CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial B R)
  let E := MvPolynomial.sumRingEquiv R A B
  let M := Scheme.Spec.mapIso E.toCommRingCatIso.op
  let p := Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename Sum.inl : MvPolynomial A R →ₐ[R] MvPolynomial (A ⊕ B) R).toRingHom)
  let q := Spec.map (CommRingCat.ofHom
    (MvPolynomial.rename Sum.inr : MvPolynomial B R →ₐ[R] MvPolynomial (A ⊕ B) R).toRingHom)
  let p' := Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := A) f.hom))
  let q' := Spec.map (CommRingCat.ofHom (MvPolynomial.C : MvPolynomial B R →+* MvPolynomial A (MvPolynomial B R)))
  have hP : M.inv ≫ p' = p := by
    change Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫ p' = p
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change E.symm (MvPolynomial.map f.hom (MvPolynomial.C r)) = MvPolynomial.rename Sum.inl (MvPolynomial.C r)
      rw [MvPolynomial.map_C, MvPolynomial.rename_C]
      exact MvPolynomial.sumRingEquiv_symm_C_C R A B r
    · intro a
      change E.symm (MvPolynomial.map f.hom (MvPolynomial.X a)) = MvPolynomial.rename Sum.inl (MvPolynomial.X a)
      rw [MvPolynomial.map_X, MvPolynomial.rename_X]
      exact MvPolynomial.sumRingEquiv_symm_X R A B a
  have hQ : M.inv ≫ q' = q := by
    change Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫ q' = q
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro r
      change E.symm (MvPolynomial.C (MvPolynomial.C r)) = MvPolynomial.rename Sum.inr (MvPolynomial.C r)
      rw [MvPolynomial.rename_C]
      exact MvPolynomial.sumRingEquiv_symm_C_C R A B r
    · intro b
      change E.symm (MvPolynomial.C (MvPolynomial.X b)) = MvPolynomial.rename Sum.inr (MvPolynomial.X b)
      rw [MvPolynomial.rename_X]
      exact MvPolynomial.sumRingEquiv_symm_C_X R A B b
  let a := Spec.map (CommRingCat.ofHom (MvPolynomial.C : R →+* MvPolynomial A R))
  let b := Spec.map f
  have h : IsPullback p' q' a b := (mvPolynomial_baseChange_isPullback A f).flip
  have hW : CommSq p q a b := by
    constructor
    rw [← hP, ← hQ, Category.assoc, Category.assoc, h.w]
  refine IsPullback.of_iso_pullback hW (M.symm ≪≫ h.isoPullback) ?_ ?_
  · change M.inv ≫ h.isoPullback.hom ≫ pullback.fst a b = p
    rw [h.isoPullback_hom_fst]
    exact hP
  · change M.inv ≫ h.isoPullback.hom ≫ pullback.snd a b = q
    rw [h.isoPullback_hom_snd]
    exact hQ

end

end Uniruledness.AbelianCover
