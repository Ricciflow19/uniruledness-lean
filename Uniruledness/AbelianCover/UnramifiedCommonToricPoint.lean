import Uniruledness.AbelianCover.ComplexPolynomialComplement
import Uniruledness.AbelianCover.ExplicitBranchBoundary
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Uniruledness.AppendixA.ClosedAffineComplexPoints
import Uniruledness.AppendixA.ToricOpens

/-!
# The common torus point avoids all four branch divisors
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private def chartAugmentation (s : Finset (Fin 6)) : ChartRing ℂ s →+* ℂ :=
  AddMonoidAlgebra.liftNCRingHom (RingHom.id ℂ)
    (1 : Multiplicative (characterMonoid s) →* ℂ) (fun _ _ => mul_comm _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem chartAugmentation_single (s : Finset (Fin 6)) (m : characterMonoid s) (c : ℂ) :
    chartAugmentation s (AddMonoidAlgebra.single m c) = c := by
  calc
    _ = (RingHom.id ℂ) c * (1 : Multiplicative (characterMonoid s) →* ℂ) (Multiplicative.ofAdd m) :=
      AddMonoidAlgebra.liftNCRingHom_single (RingHom.id ℂ)
        (1 : Multiplicative (characterMonoid s) →* ℂ) (fun _ _ => mul_comm _ _) m c
    _ = c := by simp

/-- The complex point of the torus where all characters take the
value one. -/
def toricIdentityComplexPoint : Spec (CommRingCat.of ℂ) ⟶ toricScheme ℂ :=
  Spec.map (CommRingCat.ofHom (chartAugmentation ∅)) ≫ torusInclusion ℂ

set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In every polynomial chart the torus identity has all three
coordinates equal to one. -/
theorem complexAffinePoint_one_comp_toricChart (i : MaximalChart) :
    complexAffinePoint (fun _ : Fin 3 => (1 : ℂ)) ≫ hBranchPolynomialChart ℂ i =
      toricIdentityComplexPoint := by
  let h := Finset.empty_subset (chartFacets i)
  let r := (restrictChartRing ℂ h).toRingHom
  let a : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℂ))).toRingHom
  let e := (maximalChartRingEquiv ℂ i).toRingHom
  have hMono (m : characterMonoid (chartFacets i)) (c : ℂ) :
      a (e (AddMonoidAlgebra.single m c)) = chartAugmentation ∅ (r (AddMonoidAlgebra.single m c)) := by
    change a (maximalChartRingEquiv ℂ i (AddMonoidAlgebra.single m c)) =
      chartAugmentation ∅ (restrictChartRing ℂ h (AddMonoidAlgebra.single m c))
    rw [restrictChartRing_single, chartAugmentation_single, maximalChartRingEquiv_single, hBranchMonomial_map]
    change (MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℂ))) (MvPolynomial.C c) *
      (∏ j : Fin 3, (MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℂ))) (MvPolynomial.X j) ^
        chartNatCoordinates i m j) = c
    simp
  have hRing : a.comp e = (chartAugmentation ∅).comp r :=
    AddMonoidAlgebra.ringHom_ext (hMono 0) (fun m => hMono m 1)
  rw [toricIdentityComplexPoint, ← faceMap_empty_comp ℂ i]
  change Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom e) ≫ maximalChartInclusion ℂ i =
    Spec.map (CommRingCat.ofHom (chartAugmentation ∅)) ≫ Spec.map (CommRingCat.ofHom r) ≫
      maximalChartInclusion ℂ i
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, hRing]

set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- All four branch values are nonzero at the common torus point,
for every maximal toric chart. -/
theorem hBranchPolynomialSection_at_toricIdentity_ne_zero (i : MaximalChart) (b : Fin 4) :
    MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℂ)) (hBranchPolynomialSection ℂ i b) ≠ 0 := by
  let a : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℂ))).toRingHom
  have h : a (hBranchPolynomialSection ℂ i b) = ∑ j : Fin 6, (hBranchCoefficient b j : ℂ) := by
    rw [hBranchPolynomialSection, hBranchSection_polynomial, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hBranchMonomial_map]
    change (MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℂ))) (MvPolynomial.C (hBranchCoefficient b j : ℂ)) *
      (∏ k : Fin 3, (MvPolynomial.aeval (fun _ : Fin 3 => (1 : ℂ))) (MvPolynomial.X k) ^
        chartNatCoordinates i (hBranchChartWeight i j) k) = _
    simp
  have hPos : 0 < ∑ j : Fin 6, hBranchCoefficient b j := by
    fin_cases b <;> decide
  have hNZ : (∑ j : Fin 6, (hBranchCoefficient b j : ℂ)) ≠ 0 := by exact_mod_cast hPos.ne'
  change a (hBranchPolynomialSection ℂ i b) ≠ 0
  rwa [h]

/-- In each actual maximal affine chart, avoiding the four branch equations
defines a dense path connected set. -/
theorem hBranchPolynomialSections_nonvanishing_isPathConnected_dense (i : MaximalChart) :
    let U := {z : Fin 3 → ℂ | ∀ b, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) ≠ 0}
    IsPathConnected U ∧ Dense U := by
  let q := ∏ b : Fin 4, hBranchPolynomialSection ℂ i b
  have hEq : {z : Fin 3 → ℂ | ∀ b, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) ≠ 0} =
      {z : Fin 3 → ℂ | MvPolynomial.aeval z q ≠ 0} := by
    ext z
    simp [q, map_prod, Finset.prod_ne_zero_iff]
  dsimp only
  rw [hEq]
  have hN : {z : Fin 3 → ℂ | MvPolynomial.aeval z q ≠ 0}.Nonempty := by
    rw [← hEq]
    exact ⟨fun _ => 1, hBranchPolynomialSection_at_toricIdentity_ne_zero i⟩
  exact ⟨complexPolynomial_nonvanishing_isPathConnected q hN, complexPolynomial_nonvanishing_dense q hN⟩

theorem hBranchPolynomialSections_nonvanishing_isPathConnected (i : MaximalChart) :
    IsPathConnected {z : Fin 3 → ℂ | ∀ b, MvPolynomial.aeval z (hBranchPolynomialSection ℂ i b) ≠ 0} :=
  (hBranchPolynomialSections_nonvanishing_isPathConnected_dense i).1

end

end Uniruledness.AbelianCover
