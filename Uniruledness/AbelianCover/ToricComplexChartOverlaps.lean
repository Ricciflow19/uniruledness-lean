import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Uniruledness.AbelianCover.AffineFieldPoints
import Uniruledness.AbelianCover.ExplicitBranchBoundary
import Uniruledness.AbelianCover.ExplicitToricPolynomialCharts
import Uniruledness.AppendixA.WallCurves

/-!
# Nonvanishing coordinates on complex toric chart overlaps
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- The coordinates that have to be nonzero on the overlap with
a second toric chart. -/
def complexToricChartOverlap (i j : MaximalChart) : Set V :=
  {z | ∀ k : Fin 3, chartFacet i k ∉ chartFacets j → z k ≠ 0}

private theorem complex_isPathConnected : IsPathConnected (univ : Set ℂ) :=
  (convex_univ : Convex ℝ (univ : Set ℂ)).isPathConnected univ_nonempty

private theorem puncturedComplex_isPathConnected : IsPathConnected ({0}ᶜ : Set ℂ) := by
  have hImage : Complex.exp '' (univ : Set ℂ) = {0}ᶜ := by
    ext z
    constructor
    · rintro ⟨w, _, rfl⟩
      exact Complex.exp_ne_zero w
    · intro hz
      exact ⟨Complex.log z, mem_univ _, Complex.exp_log hz⟩
  rw [← hImage]
  exact complex_isPathConnected.image Complex.continuous_exp

/-- An overlap domain is a product of complex lines and punctured
complex lines, so it is path connected. -/
theorem complexToricChartOverlap_isPathConnected (i j : MaximalChart) :
    IsPathConnected (complexToricChartOverlap i j) := by
  classical
  let U (k : Fin 3) : Set ℂ := if chartFacet i k ∈ chartFacets j then univ else {0}ᶜ
  have h : complexToricChartOverlap i j = univ.pi U := by
    ext z
    simp only [complexToricChartOverlap, mem_setOf_eq, mem_univ_pi]
    apply forall_congr'
    intro k
    by_cases hk : chartFacet i k ∈ chartFacets j <;> simp [U, hk]
  rw [h]
  apply IsPathConnected.pi
  intro k
  by_cases hk : chartFacet i k ∈ chartFacets j
  · simpa [U, hk] using complex_isPathConnected
  · simpa [U, hk] using puncturedComplex_isPathConnected

theorem hBranchPolynomialChart_range (i : MaximalChart) :
    range (hBranchPolynomialChart ℂ i) = range (maximalChartInclusion ℂ i) := by
  let e := (maximalChartRingEquiv ℂ i).toRingEquiv.toCommRingCatIso
  let h := Scheme.Spec.mapIso e.op
  have hSurj : Function.Surjective h.hom := by
    intro y
    exact ⟨h.inv y, congrArg (fun f : faceScheme ℂ (chartFacets i) ⟶
      faceScheme ℂ (chartFacets i) => f y) h.inv_hom_id⟩
  change range (maximalChartInclusion ℂ i ∘ h.hom) = _
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨h.hom y, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨w, hw⟩ := hSurj y
    exact ⟨w, congrArg (maximalChartInclusion ℂ i) hw⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The scheme point defined by the given complex coordinates lies
in the second chart exactly when the coordinates of the removed rays
are nonzero. -/
theorem hBranchPolynomialChart_evaluation_mem_otherChart_iff (i j : MaximalChart) (z : V) :
    hBranchPolynomialChart ℂ i (affineFieldPoint (MvPolynomial.aeval (R := ℂ) z).toRingHom) ∈
      range (hBranchPolynomialChart ℂ j) ↔ z ∈ complexToricChartOverlap i j := by
  classical
  let s := chartFacets i ∩ chartFacets j
  let m := faceMonomial ℂ (Finset.Subset.rfl : chartFacets i ⊆ _) s
  let f : MvPolynomial (Fin 3) ℂ →+* ℂ := (MvPolynomial.aeval z).toRingHom
  let e := (maximalChartRingEquiv ℂ i).toRingHom
  rw [hBranchPolynomialChart_range]
  change affineFieldPoint (f.comp e) ∈
    (maximalChartInclusion ℂ i) ⁻¹' range (maximalChartInclusion ℂ j) ↔ _
  rw [maximalChart_preimage_range]
  change f (e m) ≠ 0 ↔ _
  have hExp (k : Fin 3) (c : characterMonoid (chartFacets i))
      (hc : c.val = faceDenominator i s) :
      chartNatCoordinates i c k = if chartFacet i k ∈ chartFacets j then 0 else 1 := by
    change (rayPairing (chartFacet i k) c.val).toNat = _
    have hFacet : chartFacet i k ∈ chartFacets i := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    rw [hc, faceDenominator_pairing hFacet]
    by_cases hk : chartFacet i k ∈ chartFacets j
    · simp [s, hk, hFacet]
    · simp [s, hk]
  have hEval : f (e m) = ∏ k : Fin 3, z k ^ (if chartFacet i k ∈ chartFacets j then 0 else 1) := by
    change f (maximalChartRingEquiv ℂ i (faceMonomial ℂ _ s)) = _
    rw [faceMonomial, maximalChartRingEquiv_single, hBranchMonomial_map]
    change MvPolynomial.aeval z (MvPolynomial.C 1) *
      (∏ k : Fin 3, MvPolynomial.aeval z (MvPolynomial.X k) ^ _) = _
    simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self_apply, MvPolynomial.aeval_X, one_mul]
    apply Finset.prod_congr rfl
    intro k _
    rw [hExp k _ rfl]
  rw [hEval, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies, complexToricChartOverlap, mem_setOf_eq]
  apply forall_congr'
  intro k
  by_cases hk : chartFacet i k ∈ chartFacets j <;> simp [hk]

end

end Uniruledness.AbelianCover
