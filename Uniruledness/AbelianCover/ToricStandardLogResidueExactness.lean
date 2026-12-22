import Uniruledness.AbelianCover.ToricFaceCotangentResidues
import Uniruledness.AbelianCover.ToricLogarithmicFrameChange

/-!
# Exactness of the boundary residues in the common logarithmic frame
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

/-- The common logarithmic residue map to all boundary components
that meet an affine face. -/
noncomputable def toricStandardLogResidueFamily (s : Finset (Fin 6)) :
    (Fin 3 → ChartRing R s) →ₗ[R] (∀ a : s, BoundaryFaceRing R s a.val) :=
  LinearMap.pi (fun a => toricStandardLogResidue R a.property)

set_option backward.isDefEq.respectTransparency false in
private theorem toricChartResidue_zero_iff {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (j : Fin 3) (hj : chartFacet i j ∈ s) (v : Fin 3 → ChartRing R s) :
    diagonalResidueMap (toricFaceEquations R h) (toricStandardToChartLogEquiv R i s v) j = 0 ↔
      toricStandardLogResidue R hj v = 0 := by
  rw [diagonalResidueMap_apply, Ideal.Quotient.eq_zero_iff_mem]
  have hIdeal : Ideal.span {toricFaceEquations R h j} = RingHom.ker (boundaryResidueMap R hj).toRingHom := by
    rw [boundaryResidueMap_ker R h hj, toricFaceEquations, chartCoordinateMonomial_eq_rayEquation,
      restrictChartRing_rayEquation]
  rw [hIdeal] <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem toricChartResidue_zero_iff_family {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) (v : Fin 3 → ChartRing R s) :
    diagonalResidueMap (toricFaceEquations R h) (toricStandardToChartLogEquiv R i s v) = 0 ↔
      toricStandardLogResidueFamily R s v = 0 := by
  constructor
  · intro hz
    funext a
    obtain ⟨a, ha⟩ := a
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (h ha)
    exact (toricChartResidue_zero_iff R h j ha v).mp (congrFun hz j)
  · intro hz
    funext j
    by_cases hj : chartFacet i j ∈ s
    · exact (toricChartResidue_zero_iff R h j hj v).mpr (congrFun hz ⟨chartFacet i j, hj⟩)
    · letI := toricFaceResidue_isZero_of_not_mem R h j hj
      exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency false in
/-- A logarithmic tuple on a face is the vector of a regular differential
exactly when its residues on all the present invariant boundaries vanish. -/
theorem toricStandardLogResidueFamily_exact {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) :
    Function.Exact ((toricStandardLogCotangent R s).restrictScalars R) (toricStandardLogResidueFamily R s) := by
  intro v
  change toricStandardLogResidueFamily R s v = 0 ↔ ∃ η, toricStandardLogCotangent R s η = v
  rw [← toricChartResidue_zero_iff_family R h v]
  let e := toricStandardToChartLogEquiv R i s
  have hExact : diagonalResidueMap (toricFaceEquations R h) (e v) = 0 ↔
      ∃ η, toricFaceLogCotangent R h η = e v :=
    toricFaceCotangentResidue_exact R h (e v)
  rw [hExact]
  have hCoords (η : Ω[ChartRing R s⁄R]) :
      e (toricStandardLogCotangent R s η) = toricFaceLogCotangent R h η :=
    toricStandardToChartLogEquiv_cotangent R h η
  exact ⟨fun ⟨η, hη⟩ => ⟨η, e.injective ((hCoords η).trans hη)⟩,
    fun ⟨η, hη⟩ => ⟨η, (hCoords η).symm.trans (congrArg e hη)⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem toricStandardLogResidueFamily_surjective {i : MaximalChart} {s : Finset (Fin 6)}
    (h : s ⊆ chartFacets i) : Function.Surjective (toricStandardLogResidueFamily R s) := by
  intro v
  have hLift (j : Fin 3) : ∃ x : ChartRing R s, ∀ hj : chartFacet i j ∈ s,
      boundaryResidueMap R hj x = v ⟨chartFacet i j, hj⟩ := by
    by_cases hj : chartFacet i j ∈ s
    · obtain ⟨x, hx⟩ := boundaryResidueMap_surjective R hj (v ⟨chartFacet i j, hj⟩)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (hj h').elim⟩
  choose x hx using hLift
  let e := toricStandardToChartLogEquiv R i s
  refine ⟨e.symm x, ?_⟩
  funext a
  obtain ⟨a, ha⟩ := a
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (h ha)
  have hCoord : toricStandardRayFunctional R s (chartFacet i j) (e.symm x) = x j :=
    congrFun (e.apply_symm_apply x) j
  change boundaryResidueMap R ha (toricStandardRayFunctional R s (chartFacet i j) (e.symm x)) =
    v ⟨chartFacet i j, ha⟩
  rw [hCoord]
  exact hx j ha

end Uniruledness.AbelianCover
