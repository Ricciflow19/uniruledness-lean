import Uniruledness.AbelianCover.DiagonalResidueSequence
import Uniruledness.AbelianCover.ToricFaceCotangentBasis

/-!
# The cotangent residue sequence on every affine toric face
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

noncomputable def toricFaceEquations {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) : Fin 3 → ChartRing R s :=
  fun j => restrictChartRing R h (chartCoordinateMonomial R i j)

/-- The logarithmic coefficients in the frame inherited from a maximal
chart, evaluated on its affine face. -/
noncomputable def toricFaceLogCotangent {i : MaximalChart} {s : Finset (Fin 6)}
    (_ : s ⊆ chartFacets i) : Ω[ChartRing R s⁄R] →ₗ[ChartRing R s] (Fin 3 → ChartRing R s) :=
  LinearMap.pi (fun j => toricRayCotangent R s (chartFacet i j))

noncomputable def toricFaceCotangentCoordinates {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) : Ω[ChartRing R s⁄R] ≃ₗ[ChartRing R s] (Fin 3 → ChartRing R s) :=
  (toricFaceCotangentBasis R h).repr.trans
    (Finsupp.linearEquivFunOnFinite (ChartRing R s) (ChartRing R s) (Fin 3))

set_option backward.isDefEq.respectTransparency false in
/-- Passing from the regular basis to the logarithmic frame multiplies
each coordinate by the corresponding boundary equation. -/
theorem toricFaceLogCotangent_eq_diagonal {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) :
    toricFaceLogCotangent R h = (diagonalEquationMap (toricFaceEquations R h)).comp
      (toricFaceCotangentCoordinates R h).toLinearMap := by
  let b := toricFaceCotangentBasis R h
  apply b.ext
  intro r
  funext j
  change toricRayCotangent R s (chartFacet i j) (b r) =
    diagonalEquationMap (toricFaceEquations R h) (toricFaceCotangentCoordinates R h (b r)) j
  rw [toricRayCotangent_faceBasis, diagonalEquationMap_apply]
  change (if r = j then restrictChartRing R h (chartCoordinateMonomial R i r) else 0) =
    restrictChartRing R h (chartCoordinateMonomial R i j) * b.repr (b r) j
  rw [b.repr_self]
  by_cases he : r = j <;> simp [Finsupp.single_apply, he, eq_comm]

theorem toricFaceCotangentResidue_exact {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) :
    Function.Exact (toricFaceLogCotangent R h) (diagonalResidueMap (toricFaceEquations R h)) := by
  rw [toricFaceLogCotangent_eq_diagonal]
  intro v
  change diagonalResidueMap (toricFaceEquations R h) v = 0 ↔ ∃ η,
    diagonalEquationMap (toricFaceEquations R h) (toricFaceCotangentCoordinates R h η) = v
  have hExact : diagonalResidueMap (toricFaceEquations R h) v = 0 ↔
      ∃ x, diagonalEquationMap (toricFaceEquations R h) x = v :=
    diagonalResidue_exact (toricFaceEquations R h) v
  rw [hExact]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨(toricFaceCotangentCoordinates R h).symm x, by simpa only [LinearEquiv.apply_symm_apply] using hx⟩
  · rintro ⟨η, hη⟩
    exact ⟨toricFaceCotangentCoordinates R h η, hη⟩

/-- A ray outside the chosen face has an invertible equation, so its
coordinate in the residue sequence is a zero module. -/
theorem toricFaceResidue_isZero_of_not_mem {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (j : Fin 3) (hj : chartFacet i j ∉ s) :
    Subsingleton (ChartRing R s ⧸ Ideal.span {toricFaceEquations R h j}) := by
  rw [show Ideal.span {toricFaceEquations R h j} = ⊤ from
    Ideal.span_singleton_eq_top.mpr (chartCoordinateMonomial_face_isUnit R h j hj)]
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_top : y ∈ (⊤ : Ideal (ChartRing R s)))

end Uniruledness.AbelianCover
