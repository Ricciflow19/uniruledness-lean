import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Uniruledness.AbelianCover.ToricLogarithmicDerivations
import Uniruledness.AppendixA.ChartUnits

/-!
# The regular cotangent module in a maximal toric logarithmic frame
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA KaehlerDifferential TensorProduct

variable (R : Type*) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- Kähler differentials of the primitive monomials give the polynomial
coordinate basis of a maximal affine toric chart. -/
noncomputable def maximalChartCotangentBasis (i : MaximalChart) :
    Module.Basis (Fin 3) (ChartRing R (chartFacets i)) Ω[ChartRing R (chartFacets i)⁄R] := by
  let A := ChartRing R (chartFacets i)
  let P := MvPolynomial (Fin 3) R
  let e : P ≃ₐ[R] A := (maximalChartRingEquiv R i).symm
  letI : Algebra P A := e.toRingHom.toAlgebra
  letI : IsScalarTower R P A := IsScalarTower.of_algebraMap_eq (fun r => (e.commutes r).symm)
  let e' : P ≃ₐ[P] A := AlgEquiv.ofBijective (Algebra.ofId P A) e.bijective
  letI : Algebra.FormallyEtale P A := Algebra.FormallyEtale.of_equiv e'
  exact ((mvPolynomialBasis R (Fin 3)).baseChange A).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R P A)

set_option backward.isDefEq.respectTransparency false in
theorem maximalChartCotangentBasis_apply (i : MaximalChart) (j : Fin 3) :
    maximalChartCotangentBasis R i j =
      D R (ChartRing R (chartFacets i)) (chartCoordinateMonomial R i j) := by
  unfold maximalChartCotangentBasis
  rw [Module.Basis.map_apply, Module.Basis.baseChange_apply, mvPolynomialBasis_apply,
    tensorKaehlerEquivOfFormallyEtale_apply, mapBaseChange_tmul, one_smul, map_D]
  exact congrArg (D R (ChartRing R (chartFacets i)))
    ((maximalChartRingEquiv R i).symm_apply_eq.mpr
      (maximalChartRingEquiv_coordinateMonomial R i j).symm)

/-- Take all three log coefficients using the rays of the chosen maximal chart. -/
noncomputable def maximalChartLogCotangent (i : MaximalChart) :
    Ω[ChartRing R (chartFacets i)⁄R] →ₗ[ChartRing R (chartFacets i)]
      (Fin 3 → ChartRing R (chartFacets i)) :=
  LinearMap.pi (fun j => toricRayCotangent R (chartFacets i) (chartFacet i j))

theorem maximalChartLogCotangent_apply (i : MaximalChart)
    (η : Ω[ChartRing R (chartFacets i)⁄R]) (j : Fin 3) :
    maximalChartLogCotangent R i η j =
      (maximalChartCotangentBasis R i).repr η j * chartCoordinateMonomial R i j := by
  classical
  let b := maximalChartCotangentBasis R i
  have he : toricRayCotangent R (chartFacets i) (chartFacet i j) =
      (chartCoordinateMonomial R i j) • b.coord j := by
    apply b.ext
    intro r
    have hr : toricRayCotangent R (chartFacets i) (chartFacet i j) (b r) =
        if r = j then chartCoordinateMonomial R i r else 0 := by
      rw [show b r = _ from maximalChartCotangentBasis_apply R i r, toricRayCotangent_chartCoordinate]
    rw [hr]
    simp only [LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul]
    by_cases h : r = j <;> simp [h, eq_comm]
  change toricRayCotangent R (chartFacets i) (chartFacet i j) η = _
  rw [he, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, mul_comm]

/-- A log-coordinate tuple is regular exactly when each coordinate is
divisible by the local equation of its toric boundary component. -/
theorem maximalChartLogCotangent_exists_iff (i : MaximalChart)
    (x : Fin 3 → ChartRing R (chartFacets i)) :
    (∃ η, maximalChartLogCotangent R i η = x) ↔
      ∀ j, chartCoordinateMonomial R i j ∣ x j := by
  constructor
  · rintro ⟨η, rfl⟩ j
    rw [maximalChartLogCotangent_apply, mul_comm]
    exact dvd_mul_right _ _
  · intro h
    choose a ha using h
    let b := maximalChartCotangentBasis R i
    let η := b.repr.symm (Finsupp.equivFunOnFinite.symm a)
    refine ⟨η, ?_⟩
    funext j
    rw [maximalChartLogCotangent_apply, show (b.repr η) j = a j by simp [η], ha, mul_comm]

/-- Over a domain the regular cotangent module embeds in its logarithmic
coordinate module. -/
theorem maximalChartLogCotangent_injective [IsDomain R] (i : MaximalChart) :
    Function.Injective (maximalChartLogCotangent R i) := by
  letI := chartRing_isDomain R (chartFacets i)
  intro η θ h
  apply (maximalChartCotangentBasis R i).repr.injective
  apply Finsupp.ext
  intro j
  have hx : chartCoordinateMonomial R i j ≠ 0 := by
    intro hzero
    have hX := congrArg (maximalChartRingEquiv R i) hzero
    rw [maximalChartRingEquiv_coordinateMonomial, map_zero] at hX
    exact MvPolynomial.X_ne_zero j hX
  apply mul_right_cancel₀ hx
  rw [← maximalChartLogCotangent_apply, ← maximalChartLogCotangent_apply, h]

end Uniruledness.AbelianCover
