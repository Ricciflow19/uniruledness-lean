import Mathlib.AlgebraicGeometry.Birational.Birational
import Uniruledness.AppendixA.WallCurveRational
import Uniruledness.AppendixA.ToricOpens

/-!
# Rationality over the coefficient scheme

The toric scheme has a dense polynomial chart of dimension three.
The corresponding affine-line charts give the same rationality
statement for the wall curves.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

variable (R : Type u) [CommRing R]

private theorem specMap_algEquiv_comp_algebraMap
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] (b : A ≃ₐ[R] B) :
    Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R A)) =
      Spec.map (CommRingCat.ofHom (algebraMap R B)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun h : R →+* B => Spec.map (CommRingCat.ofHom h))
    (RingHom.ext b.commutes)

private theorem isRationalOver_of_polynomial_chart {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of R)) (n : Type u)
    (j : Spec (CommRingCat.of (MvPolynomial n R)) ⟶ X)
    [IsOpenImmersion j] [IsDominant j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial n R)))) :
    Scheme.IsRationalOver f := by
  let A := CommRingCat.of R
  let e := AffineSpace.SpecIso n A
  let g := e.hom ≫ j
  let _ : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion (e.hom ≫ j))
  let _ : IsDominant g := inferInstanceAs (IsDominant (e.hom ≫ j))
  have hg : g ≫ f = (𝔸(n; Spec A) ↘ Spec A) := by
    change (e.hom ≫ j) ≫ f = _
    rw [Category.assoc, hj]
    have he : e.inv ≫ 𝔸(n; Spec A) ↘ Spec A =
        Spec.map (CommRingCat.ofHom (algebraMap R (MvPolynomial n R))) :=
      AffineSpace.SpecIso_inv_over (n := n) A
    rw [← he, Iso.hom_inv_id_assoc]
  exact ⟨n, (g.birationalOver f _ hg).symm⟩

/-- Every maximal toric chart is dense, as it contains the torus. -/
theorem maximalChartInclusion_denseRange (i : MaximalChart) :
    DenseRange (maximalChartInclusion R i) := by
  apply (torusInclusion_denseRange R).mono
  rintro _ ⟨x, rfl⟩
  refine ⟨faceMap R (Finset.empty_subset (chartFacets i)) x, ?_⟩
  exact congrArg (fun h : faceScheme R ∅ ⟶ toricScheme R => h x) (faceMap_empty_comp R i)

set_option backward.isDefEq.respectTransparency false in
/-- The toric scheme is rational over the coefficient scheme. -/
theorem toricStructureMap_isRationalOver : Scheme.IsRationalOver (toricStructureMap R) := by
  let i : MaximalChart := 0
  let n := ULift.{u} (Fin 3)
  let e : Fin 3 ≃ n := Equiv.ulift.symm
  let b := (maximalChartRingEquiv R i).trans (MvPolynomial.renameEquiv R e)
  let k : Spec (CommRingCat.of (MvPolynomial n R)) ⟶ faceScheme R (chartFacets i) :=
    Spec.map (CommRingCat.ofHom b.toRingHom)
  let j := k ≫ maximalChartInclusion R i
  let _ : IsIso (CommRingCat.ofHom b.toRingHom) :=
    inferInstanceAs (IsIso b.toRingEquiv.toCommRingCatIso.hom)
  let _ : IsIso k := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom b.toRingHom)))
  let _ : IsOpenImmersion (maximalChartInclusion R i) := maximalChartInclusion_isOpenImmersion R i
  let _ : IsDominant (maximalChartInclusion R i) := ⟨maximalChartInclusion_denseRange R i⟩
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (k ≫ maximalChartInclusion R i))
  let _ : IsDominant j := inferInstanceAs (IsDominant (k ≫ maximalChartInclusion R i))
  apply isRationalOver_of_polynomial_chart R (toricStructureMap R) n j
  change (k ≫ maximalChartInclusion R i) ≫ toricStructureMap R = _
  rw [Category.assoc k (maximalChartInclusion R i) (toricStructureMap R),
    maximalChartInclusion_comp_structureMap R i, faceStructureMap]
  exact specMap_algEquiv_comp_algebraMap R b

/-- Each geometric wall curve is rational over the coefficient scheme. -/
theorem wallStructureMap_isRationalOver [IsDomain R] (w : WallIndex) :
    Scheme.IsRationalOver (wallStructureMap R w) := by
  let n := ULift.{u} (Fin 1)
  let b := (MvPolynomial.uniqueAlgEquiv R n).symm
  let k := Spec.map (CommRingCat.ofHom b.toRingHom)
  let j := k ≫ wallAffineChart R w 0
  let _ : IsIso (CommRingCat.ofHom b.toRingHom) :=
    inferInstanceAs (IsIso b.toRingEquiv.toCommRingCatIso.hom)
  let _ : IsIso k := inferInstanceAs (IsIso (Spec.map (CommRingCat.ofHom b.toRingHom)))
  let _ : IsOpenImmersion (wallAffineChart R w 0) := wallAffineChart_isOpenImmersion R w 0
  let _ : IsDominant (wallAffineChart R w 0) := ⟨wallAffineChart_denseRange R w 0⟩
  let _ : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (k ≫ wallAffineChart R w 0))
  let _ : IsDominant j := inferInstanceAs (IsDominant (k ≫ wallAffineChart R w 0))
  apply isRationalOver_of_polynomial_chart R (wallStructureMap R w) n j
  change (k ≫ wallAffineChart R w 0) ≫ (wallCurveInclusion R w ≫ toricStructureMap R) = _
  rw [Category.assoc, wallAffineChart_comp_structureMap]
  exact specMap_algEquiv_comp_algebraMap R b

end Uniruledness.AppendixA
