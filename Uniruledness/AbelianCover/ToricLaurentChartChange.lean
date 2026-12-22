import Uniruledness.AbelianCover.ToricLaurentCoefficientUniqueness
import Uniruledness.AbelianCover.ToricAnalyticCechCover
import Uniruledness.AbelianCover.ToricVertexMonomialJacobian

/-!
# Transport of Laurent weights between toric vertex charts
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ

/-- View a row of three Laurent exponents as a toric character. -/
def toricLaurentExponentEquiv : Ray ≃ Character where
  toFun := toricLaurentExponent
  invFun m := ⟨m 0, m 1, m 2⟩
  left_inv _ := rfl
  right_inv m := by funext j; fin_cases j <;> rfl

private def chartCharacterEquiv (i : MaximalChart) : Character ≃ Character where
  toFun := chartCoordinates i
  invFun := fromChartCoordinates i
  left_inv := fromChartCoordinates_chart i
  right_inv := chartCoordinates_from i

/-- The exponents of a global toric weight in the chosen vertex coordinates. -/
def toricLaurentChartExponentEquiv (i : MaximalChart) : Ray ≃ Ray :=
  toricLaurentExponentEquiv.trans ((chartCharacterEquiv i).trans toricLaurentExponentEquiv.symm)

private theorem chartCoordinates_sum_change (i j : MaximalChart) (m : Character) (k : Fin 3) :
    (∑ b : Fin 3, chartCoordinates i (dualCharacter j b) k * chartCoordinates j m b) =
      chartCoordinates i m k := by
  have hTerm (b : Fin 3) :
      rayPairing (chartFacet i k) (chartCoordinates j m b • dualCharacter j b) =
        chartCoordinates i (dualCharacter j b) k * chartCoordinates j m b := by
    let s := chartCoordinates j m b
    let d := dualCharacter j b
    let r := ray (chartFacet i k)
    change r.x * (s • d) 0 + r.y * (s • d) 1 + r.z * (s • d) 2 =
      (r.x * d 0 + r.y * d 1 + r.z * d 2) * s
    simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_id]
    ring
  have h := congrArg (rayPairing (chartFacet i k)) (fromChartCoordinates_chart j m)
  rw [fromChartCoordinates, map_sum] at h
  exact (Finset.sum_congr rfl (fun b _ => (hTerm b).symm)).trans h

set_option maxHeartbeats 7200000 in
/-- The expression of a torus character is unchanged when the
coordinates and its exponents are changed together to another vertex. -/
theorem toricLaurentChartMonomial_change {G : Type*} [CommGroupWithZero G]
    (i j : MaximalChart) (z : Fin 3 → G) (hz : ∀ k, z k ≠ 0) (m : Character) :
    (∏ b : Fin 3, (∏ k : Fin 3, z k ^ toricVertexChangeExponents i j b k) ^ chartCoordinates j m b) =
      ∏ k : Fin 3, z k ^ chartCoordinates i m k := by
  calc
    _ = ∏ b : Fin 3, ∏ k : Fin 3, z k ^
          (chartCoordinates i (dualCharacter j b) k * chartCoordinates j m b) := by
      apply Finset.prod_congr rfl
      intro b _
      rw [← Finset.prod_zpow]
      simp only [toricVertexChangeExponents, zpow_mul]
    _ = ∏ k : Fin 3, ∏ b : Fin 3, z k ^
          (chartCoordinates i (dualCharacter j b) k * chartCoordinates j m b) := Finset.prod_comm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro k _
      rw [← chartCoordinates_sum_change i j m k, Fin.sum_univ_three, Fin.prod_univ_three,
        zpow_add₀ (hz k), zpow_add₀ (hz k)]

/-- On the common torus, the ordinary points of the two vertex charts
are related by the indicated monomial coordinates. -/
theorem toricComplexVertexMap_monomial_change (i j : MaximalChart) (z : V)
    (hz : ∀ k, z k ≠ 0) :
    toricComplexVertexMap j (toricMonomialMap (toricVertexChangeExponents i j) z) =
      toricComplexVertexMap i z := by
  have hOpen := (toricComplexVertexMap_mem_toricAnalyticVertexOpen i j z).mpr (fun k _ => hz k)
  change toricComplexVertexMap i z ∈ (toricComplexVertexChart j).source at hOpen
  rw [toricComplexVertexChart_source] at hOpen
  obtain ⟨w, hw⟩ := hOpen
  rw [← toricComplexVertexMap_eq_monomial i j z w hz hw.symm]
  exact hw

/-- All coordinates remain nonzero after a toric monomial change. -/
theorem toricVertexMonomialChange_ne_zero (i j : MaximalChart) {z : V}
    (hz : ∀ k, z k ≠ 0) :
    ∀ b, toricMonomialMap (toricVertexChangeExponents i j) z b ≠ 0 := by
  intro b
  exact Finset.prod_ne_zero_iff.mpr (fun k _ => zpow_ne_zero _ (hz k))

/-- The ordinary complex monomial value is independent of the vertex
chart in which its global weight is written. -/
theorem toricLaurentMonomial_vertex_change (i j : MaximalChart) (z : V)
    (hz : ∀ k, z k ≠ 0) (m : Ray) :
    toricLaurentMonomial (toricMonomialMap (toricVertexChangeExponents i j) z)
      (toricLaurentChartExponentEquiv j m) =
        toricLaurentMonomial z (toricLaurentChartExponentEquiv i m) := by
  have h (k : MaximalChart) (w : V) :
      toricLaurentMonomial w (toricLaurentChartExponentEquiv k m) =
        ∏ b : Fin 3, w b ^ chartCoordinates k (toricLaurentExponent m) b := by
    rw [Fin.prod_univ_three]
    rfl
  rw [h, h]
  exact toricLaurentChartMonomial_change i j z hz (toricLaurentExponent m)

/-- Positive radii transform by the same monomial formula. -/
def toricVertexRadiusChange (i j : MaximalChart) (r : Fin 3 → ℝ) (b : Fin 3) : ℝ :=
  ∏ k : Fin 3, r k ^ toricVertexChangeExponents i j b k

theorem toricVertexRadiusChange_pos (i j : MaximalChart) {r : Fin 3 → ℝ}
    (hr : ∀ k, 0 < r k) (b : Fin 3) : 0 < toricVertexRadiusChange i j r b :=
  Finset.prod_pos (fun k _ => zpow_pos (hr k) _)

/-- Weighting a Laurent family by a polyradius is invariant under the
corresponding chart change and reindexing. -/
theorem toricLaurentRadiusWeight_vertex_change (i j : MaximalChart) (r : Fin 3 → ℝ)
    (hr : ∀ k, 0 < r k) (m : Ray) :
    toricLaurentRadiusWeight (toricVertexRadiusChange i j r) (toricLaurentChartExponentEquiv j m) =
      toricLaurentRadiusWeight r (toricLaurentChartExponentEquiv i m) := by
  have h (k : MaximalChart) (w : Fin 3 → ℝ) :
      toricLaurentRadiusWeight w (toricLaurentChartExponentEquiv k m) =
        ∏ b : Fin 3, w b ^ chartCoordinates k (toricLaurentExponent m) b := by
    rw [Fin.prod_univ_three]
    rfl
  rw [h, h]
  exact toricLaurentChartMonomial_change i j r (fun k => (hr k).ne') (toricLaurentExponent m)

set_option maxHeartbeats 6600000 in
/-- A normally summable Laurent family is normally summable in any
other vertex coordinates after its integer weights are reindexed. -/
theorem toricLaurentNormallySummable_vertex_change {E : Type*} [NormedAddCommGroup E]
    (i j : MaximalChart) {a : Ray → E} (hSum : ToricLaurentNormallySummable a) :
    ToricLaurentNormallySummable (fun m =>
      a (toricLaurentChartExponentEquiv i ((toricLaurentChartExponentEquiv j).symm m))) := by
  intro r hr
  let e := (toricLaurentChartExponentEquiv j).symm.trans (toricLaurentChartExponentEquiv i)
  let R := toricVertexRadiusChange j i r
  have hR : ∀ k, 0 < R k := toricVertexRadiusChange_pos j i hr
  have h := (e.summable_iff).mpr (hSum R hR)
  change Summable (fun m : Ray => ‖a (e m)‖ * toricLaurentRadiusWeight R (e m)) at h
  have hW (m : Ray) : toricLaurentRadiusWeight R (e m) = toricLaurentRadiusWeight r m := by
    change toricLaurentRadiusWeight (toricVertexRadiusChange j i r)
      (toricLaurentChartExponentEquiv i ((toricLaurentChartExponentEquiv j).symm m)) = _
    rw [toricLaurentRadiusWeight_vertex_change j i r hr, Equiv.apply_symm_apply]
  change Summable (fun m : Ray => ‖a (e m)‖ * toricLaurentRadiusWeight r m)
  simpa only [hW] using h

end

end Uniruledness.AbelianCover
