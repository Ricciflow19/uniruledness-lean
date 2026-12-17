import Uniruledness.AbelianCover.ToricLogarithmicCotangentCharts
import Uniruledness.AppendixA.BoundaryDivisors

/-!
# The toric boundary residue sequence on a maximal affine chart
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

noncomputable def maximalChartRayIdeal (i : MaximalChart) (j : Fin 3) :
    Ideal (ChartRing R (chartFacets i)) :=
  Ideal.span {rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i j)}

theorem chartCoordinateMonomial_eq_rayEquation (i : MaximalChart) (j : Fin 3) :
    chartCoordinateMonomial R i j =
      rayEquation R (Finset.Subset.rfl : chartFacets i ⊆ _) (chartFacet i j) := by
  apply (maximalChartRingEquiv R i).injective
  rw [maximalChartRingEquiv_coordinateMonomial, maximalChartRingEquiv_rayEquation]

/-- In the logarithmic frame, reduce each coefficient modulo the equation
of its corresponding invariant boundary. -/
noncomputable def maximalChartCotangentResidue (i : MaximalChart) :
    let A := ChartRing R (chartFacets i)
    (Fin 3 → A) →ₗ[A] (∀ j, A ⧸ maximalChartRayIdeal R i j) :=
  LinearMap.pi (fun j =>
    (Ideal.Quotient.mkₐ _ (maximalChartRayIdeal R i j)).toLinearMap.comp (LinearMap.proj j))

@[simp]
theorem maximalChartCotangentResidue_apply (i : MaximalChart)
    (v : Fin 3 → ChartRing R (chartFacets i)) (j : Fin 3) :
    maximalChartCotangentResidue R i v j = Ideal.Quotient.mk (maximalChartRayIdeal R i j) (v j) :=
  rfl

theorem maximalChartCotangentResidue_surjective (i : MaximalChart) :
    Function.Surjective (maximalChartCotangentResidue R i) := by
  intro x
  choose v hv using fun j => Ideal.Quotient.mk_surjective (x j)
  exact ⟨v, funext hv⟩

/-- Regular differentials are exactly the log-coordinate vectors with
zero residue on each boundary component of the chart. -/
theorem maximalChartCotangentResidue_exact (i : MaximalChart) :
    Function.Exact (maximalChartLogCotangent R i) (maximalChartCotangentResidue R i) := by
  intro v
  change maximalChartCotangentResidue R i v = 0 ↔ ∃ η, maximalChartLogCotangent R i η = v
  rw [maximalChartLogCotangent_exists_iff]
  have h (j : Fin 3) :
      maximalChartCotangentResidue R i v j = 0 ↔ chartCoordinateMonomial R i j ∣ v j := by
    rw [maximalChartCotangentResidue_apply, Ideal.Quotient.eq_zero_iff_mem, maximalChartRayIdeal,
      Ideal.mem_span_singleton, chartCoordinateMonomial_eq_rayEquation]
  constructor
  · intro hz j
    exact (h j).mp (congrFun hz j)
  · intro hz
    exact funext (fun j => (h j).mpr (hz j))

/-- The regular cotangent module, the free logarithmic module, and the
three boundary modules form a short exact sequence on a maximal chart. -/
theorem maximalChartCotangentResidue_shortExact [IsDomain R] (i : MaximalChart) :
    Function.Injective (maximalChartLogCotangent R i) ∧
      Function.Exact (maximalChartLogCotangent R i) (maximalChartCotangentResidue R i) ∧
      Function.Surjective (maximalChartCotangentResidue R i) :=
  ⟨maximalChartLogCotangent_injective R i, maximalChartCotangentResidue_exact R i,
    maximalChartCotangentResidue_surjective R i⟩

end Uniruledness.AbelianCover
